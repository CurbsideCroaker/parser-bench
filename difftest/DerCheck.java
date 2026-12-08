import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.util.HexFormat;
import sun.security.util.DerInputStream;
import sun.security.util.DerValue;

/** Reads hex lines; prints `accept <tag> <consumed>` or `reject` per line,
 *  using the JDK's own DER reader in strict (allowBER = false) mode. */
public class DerCheck {
    public static void main(String[] args) throws Exception {
        BufferedReader r = new BufferedReader(new InputStreamReader(System.in));
        String line;
        StringBuilder out = new StringBuilder();
        while ((line = r.readLine()) != null) {
            line = line.trim();
            byte[] b;
            try { b = HexFormat.of().parseHex(line); } catch (Exception e) { out.append("badhex\n"); continue; }
            try {
                DerInputStream in = new DerInputStream(b, 0, b.length, false);
                DerValue v = in.getDerValue();
                int rest = in.available();
                out.append("accept ").append(v.getTag() & 0xff).append(' ').append(b.length - rest).append('\n');
            } catch (Throwable e) {
                out.append("reject\n");
            }
        }
        System.out.print(out);
    }
}
