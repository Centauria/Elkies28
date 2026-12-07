import DirectChecks.Residual.Group000
import DirectChecks.Residual.Group001
import DirectChecks.Residual.Group002
import DirectChecks.Residual.Group003
import DirectChecks.Residual.Group004
import DirectChecks.Residual.Group005
import DirectChecks.Residual.Group006
import DirectChecks.Residual.Group007
import DirectChecks.Residual.Group008
import DirectChecks.Residual.Group009
import DirectChecks.Residual.Group010
import DirectChecks.Residual.Group011
import DirectChecks.Residual.Group012
import DirectChecks.Residual.Group013
import DirectChecks.Residual.Group014

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem circuit_residuals_all : FlatLead.scan circuitResidualCheck 0 9200 = true :=
  (FlatLead.scan_join (check := circuitResidualCheck) (start := 0) (left := 4480) (right := 4720)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 0) (left := 1920) (right := 2560)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 0) (left := 640) (right := 1280)
    circuitResidualGroup000 (FlatLead.scan_join (check := circuitResidualCheck) (start := 640) (left := 640) (right := 640)
    circuitResidualGroup001 circuitResidualGroup002)) (FlatLead.scan_join (check := circuitResidualCheck) (start := 1920) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 1920) (left := 640) (right := 640)
    circuitResidualGroup003 circuitResidualGroup004) (FlatLead.scan_join (check := circuitResidualCheck) (start := 3200) (left := 640) (right := 640)
    circuitResidualGroup005 circuitResidualGroup006))) (FlatLead.scan_join (check := circuitResidualCheck) (start := 4480) (left := 2560) (right := 2160)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 4480) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 4480) (left := 640) (right := 640)
    circuitResidualGroup007 circuitResidualGroup008) (FlatLead.scan_join (check := circuitResidualCheck) (start := 5760) (left := 640) (right := 640)
    circuitResidualGroup009 circuitResidualGroup010)) (FlatLead.scan_join (check := circuitResidualCheck) (start := 7040) (left := 1280) (right := 880)
    (FlatLead.scan_join (check := circuitResidualCheck) (start := 7040) (left := 640) (right := 640)
    circuitResidualGroup011 circuitResidualGroup012) (FlatLead.scan_join (check := circuitResidualCheck) (start := 8320) (left := 640) (right := 240)
    circuitResidualGroup013 circuitResidualGroup014))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.circuit_residuals_all
