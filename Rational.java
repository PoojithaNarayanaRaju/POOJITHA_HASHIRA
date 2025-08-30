*// File: ShamirSSS.java
import java.io.*;
import java.math.BigInteger;
import java.util.*;
import com.google.gson.*;

/**
 * Shamir SSS recovery + wrong-share detection in Java.
 * Usage: java -cp .;gson-2.10.1.jar ShamirSSS input.json
 */
class Rational {
    // exact rational number = num / den, den > 0
    public BigInteger num;
    public BigInteger den;

    public Rational(BigInteger n, BigInteger d) {
        if (d.signum() == 0) throw new ArithmeticException("Zero denominator");
        if (d.signum() < 0) { n = n.negate(); d = d.negate(); }
        BigInteger g = n.gcd(d);
        if (!g.equals(BigInteger.ONE)) {
            n = n.divide(g);
            d = d.divide(g);
        }
        this.num = n;
        this.den = d;
    }
    public Rational(BigInteger n) { this(n, BigInteger.ONE); }
    public static Rational zero() { return new Rational(BigInteger.ZERO); }
    public static Rational one() { return new Rational(BigInteger.ONE); }

    public Rational add(Rational r) {
        BigInteger newNum = this.num.multiply(r.den).add(r.num.multiply(this.den));
        BigInteger newDen = this.den.multiply(r.den);
        return new Rational(newNum, newDen);
    }
    public Rational subtract(Rational r) {
        BigInteger newNum = this.num.multiply(r.den).subtract(r.num.multiply(this.den));
        BigInteger newDen = this.den.multiply(r.den);
        return new Rational(newNum, newDen);
    }
    public Rational multiply(Rational r) {
        return new Rational(this.num.multiply(r.num), this.den.multiply(r.den));
    }
    public Rational divide(Rational r) {
        if (r.num.signum() == 0) throw new ArithmeticException("Divide by zero rational");
        return new Rational(this.num.multiply(r.den), this.den.multiply(r.num));
    }
    public boolean equals(Rational r) {
        return this.num.equals(r.num) && this.den.equals(r.den);
    }
    public BigInteger toBigIntegerIfIntegral() {
        if (this.den.equals(BigInteger.ONE)) return this.num;
        if (this.num.mod(this.den).equals(BigInteger.ZERO)) return this.num.divide(this.den);
        return null;
    }
    public String toString() {
        if (den.equals(BigInteger.ONE)) return num.toString();
        return num + "/" + den;
    }
}

class Point {
    public final int x;        // small integer index (given as the JSON key)
    public final BigInteger y; // value (converted from base -> BigInteger)
    public final String id;    // original key string
    public Point(String id, int x, BigInteger y) { this.id = id; this.x = x; this.y = y; }
}

public class ShamirSSS {

    // Lagrange interpolation at x=0 for given k points: returns Rational c = f(0)
    static Rational lagrangeAtZero(List<Point> pts) {
        int k = pts.size();
        Rational c = Rational.zero();
        for (int i = 0; i < k; ++i) {
            BigInteger xi = BigInteger.valueOf(pts.get(i).x);
            Rational yi = new Rational(pts.get(i).y);
            Rational li = Rational.one();
            for (int j = 0; j < k; ++j) {
                if (i == j) continue;
                BigInteger xj = BigInteger.valueOf(pts.get(j).x);
                // li *= (0 - xj) / (xi - xj)
                Rational num = new Rational(xj.negate());
                Rational den = new Rational(xi.subtract(xj));
                li = li.multiply(num.divide(den));
            }
            c = c.add(yi.multiply(li));
        }
        return c;
    }

    // Solve for polynomial coefficients (degree = k-1) with rational Gaussian elimination
    // pts: k points (x,y). returns coeffs high->...->c as Rational[]
    static Rational[] solveCoefficients(List<Point> pts) {
        int k = pts.size();
        // Build augmented matrix [A | b], A is k x k, b is k x 1
        Rational[][] A = new Rational[k][k+1];
        for (int r = 0; r < k; ++r) {
            BigInteger x = BigInteger.valueOf(pts.get(r).x);
            // row: x^(k-1), x^(k-2), ..., x^0 (1)
            for (int c = 0; c < k; ++c) {
                BigInteger xp = x.pow(k - 1 - c);
                A[r][c] = new Rational(xp);
            }
            A[r][k] = new Rational(pts.get(r).y);
        }
        // Gaussian elimination to RREF
        int row = 0;
        for (int col = 0; col < k && row < k; ++col) {
            // find pivot
            int sel = row;
            while (sel < k && A[sel][col].equals(Rational.zero())) sel++;
            if (sel == k) continue;
            if (sel != row) {
                Rational[] tmp = A[sel]; A[sel] = A[row]; A[row] = tmp;
            }
            // Normalize pivot row
            Rational pivot = A[row][col];
            for (int j = col; j <= k; ++j) A[row][j] = A[row][j].divide(pivot);
            // Eliminate other rows
            for (int i = 0; i < k; ++i) {
                if (i == row) continue;
                Rational factor = A[i][col];
                if (!factor.equals(Rational.zero())) {
                    for (int j = col; j <= k; ++j) {
                        A[i][j] = A[i][j].subtract(A[row][j].multiply(factor));
                    }
                }
            }
            row++;
        }
        // Read solution: after RREF, diagonal 1's produce solution in last column
        Rational[] coeffs = new Rational[k];
        for (int i = 0; i < k; ++i) coeffs[i] = A[i][k];
        return coeffs; // [a_{k-1}, ..., a_1, c]
    }

    // Evaluate polynomial (coeffs high->low) at integer x, return Rational
    static Rational evalPoly(Rational[] coeffs, int x) {
        Rational res = Rational.zero();
        Rational rx = new Rational(BigInteger.valueOf(x));
        for (int i = 0; i < coeffs.length; ++i) {
            res = res.multiply(rx).add(coeffs[i]);
        }
        return res;
    }

    // Convert string value from given base to BigInteger
    static BigInteger parseValue(String valueStr, int base) {
        // base can be 2..36 (BigInteger supports up to 36)
        return new BigInteger(valueStr, base);
    }

    // main pipeline
    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.out.println("Usage: java -cp .;gson-2.10.1.jar ShamirSSS input.json");
            return;
        }
        String fname = args[0];
        Gson gson = new Gson();
        JsonObject json;
        try (Reader r = new FileReader(fname)) {
            json = JsonParser.parseReader(r).getAsJsonObject();
        }

        JsonObject keys = json.getAsJsonObject("keys");
        int n = keys.get("n").getAsInt();
        int k = keys.get("k").getAsInt();

        // Collect points in order of keys (ignore "keys")
        List<Point> points = new ArrayList<>();
        for (Map.Entry<String, JsonElement> e : json.entrySet()) {
            String key = e.getKey();
            if (key.equals("keys")) continue;
            JsonObject obj = e.getValue().getAsJsonObject();
            int base = Integer.parseInt(obj.get("base").getAsString());
            String valueStr = obj.get("value").getAsString();
            BigInteger val = parseValue(valueStr, base);
            int x;
            try { x = Integer.parseInt(key); } catch (Exception ex) {
                // fallback: if key name is non-numeric, ignore
                continue;
            }
            points.add(new Point(key, x, val));
        }
        if (points.size() < k) {
            System.out.println("Insufficient shares in JSON.");
            return;
        }

        // For every combination of k points, compute c = f(0)
        Map<BigInteger, Integer> freq = new HashMap<>();
        Map<BigInteger, List<Point>> winnerComboMap = new HashMap<>();

        List<int[]> combos = new ArrayList<>();
        // generate combinations by indexes
        int m = points.size();
        int[] idx = new int[k];
        for (int i = 0; i < k; ++i) idx[i] = i;
        while (true) {
            // build combo list
            List<Point> combo = new ArrayList<>();
            for (int j = 0; j < k; ++j) combo.add(points.get(idx[j]));
            Rational cRat = lagrangeAtZero(combo);
            BigInteger cInt = cRat.toBigIntegerIfIntegral();
            if (cInt != null) {
                freq.put(cInt, freq.getOrDefault(cInt, 0) + 1);
                if (!winnerComboMap.containsKey(cInt)) winnerComboMap.put(cInt, combo);
            }
            // next combination lexicographically
            int t = k - 1;
            while (t >= 0 && idx[t] == m - k + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int j = t+1; j < k; ++j) idx[j] = idx[j-1] + 1;
        }

        if (freq.isEmpty()) {
            System.out.println("No integral secrets found from any k-subset.");
            return;
        }
        // pick most frequent secret
        BigInteger secret = null;
        int best = -1;
        for (Map.Entry<BigInteger,Integer> e : freq.entrySet()) {
            if (e.getValue() > best) { best = e.getValue(); secret = e.getKey(); }
        }
        // get a winning combo
        List<Point> winningCombo = winnerComboMap.get(secret);

        // Reconstruct polynomial coefficients from winning combo
        Rational[] coeffs = solveCoefficients(winningCombo); // [a_{k-1} ... c]
        // Validate all points
        List<String> wrongIds = new ArrayList<>();
        for (Point p : points) {
            Rational val = evalPoly(coeffs, p.x); // rational
            Rational actual = new Rational(p.y);
            if (!val.equals(actual)) wrongIds.add(p.id);
        }

        // Output result (JSON-like)
        System.out.println("{");
        System.out.println("  \"secret\": { \"dec\": \"" + secret.toString() + "\", \"hex\": \"" + secret.toString(16).toUpperCase() + "\" },");
        System.out.println("  \"wrong_shares\": " + new Gson().toJson(wrongIds));
        System.out.println("}");
    }
}
*