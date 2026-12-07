import FinalChecks.Residual.Group000
import FinalChecks.Residual.Group001
import FinalChecks.Residual.Group002
import FinalChecks.Residual.Group003
import FinalChecks.Residual.Group004
import FinalChecks.Residual.Group005
import FinalChecks.Residual.Group006
import FinalChecks.Residual.Group007
import FinalChecks.Residual.Group008
import FinalChecks.Residual.Group009

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem residuals_all : FlatLead.scan residualCheck 0 9200 = true :=
  (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 4800) (right := 4400)
    (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := residualCheck) (start := 0) (left := 960) (right := 960)
    residualGroup000 residualGroup001) (FlatLead.scan_join (check := residualCheck) (start := 1920) (left := 960) (right := 1920)
    residualGroup002 (FlatLead.scan_join (check := residualCheck) (start := 2880) (left := 960) (right := 960)
    residualGroup003 residualGroup004))) (FlatLead.scan_join (check := residualCheck) (start := 4800) (left := 1920) (right := 2480)
    (FlatLead.scan_join (check := residualCheck) (start := 4800) (left := 960) (right := 960)
    residualGroup005 residualGroup006) (FlatLead.scan_join (check := residualCheck) (start := 6720) (left := 960) (right := 1520)
    residualGroup007 (FlatLead.scan_join (check := residualCheck) (start := 7680) (left := 960) (right := 560)
    residualGroup008 residualGroup009))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.residuals_all
