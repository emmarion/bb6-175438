From BusyCoq Require Individual62 TM.
From L3 Require lin3xt5_base.
From L3 Require lin3e223_place lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e555_order lin3e573_order lin3e668_law lin3e671_law lin3e695_law lin3e696_last lin3e697_power lin3e699_guard lin3e699_pin lin3e787_stop lin3e83_law lin3e92_crossz lin3e9_unit lin3f27_link lin3i04_start lin3i20_start lin3i22_rear lin3i23_num lin3r_rules lin3v05_end lin3w12_root lin3w12_turn lin3w13_rootg lin3w24_turn35 lin3w27_under lin3w48_c_w12_level lin3w48_fast lin3w48_pow lin3w57_num lin3x47_step.
Module Turn.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e699_pin lin3e787_stop lin3e92_crossz.
Local Open Scope Z_scope.
Local Opaque Yq pK lin3e35_kap.P0K lastTurn Z.pow.
Definition p103 : nat := proj1_sig (lin3w57_num.big 21907122022245965211486467331375117678156439139635108400884344 eq_refl).
Definition q103 : nat := S p103.
Lemma p103_val : Z.of_nat p103=21907122022245965211486467331375117678156439139635108400884344.
Proof. exact (proj2_sig (lin3w57_num.big 21907122022245965211486467331375117678156439139635108400884344 eq_refl)). Qed.
Lemma q103_val : Z.of_nat q103=21907122022245965211486467331375117678156439139635108400884345.
Proof. unfold q103. rewrite Nat2Z.inj_succ,p103_val. reflexivity. Qed.
Lemma scale103 : pK 103=788470933716411228532589399975397116970894268949423684521208487.
Proof. rewrite pK_l. vm_compute. reflexivity. Qed.
Lemma yq103 : Yq 103 20 5=5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992.
Proof. vm_compute. reflexivity. Qed.
Lemma meas_up103 : lam2^21907122022245965211486467331375117678156439139635108400884347*(5*256*1021*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992)<2^788470933716411228532589399975397116970894268949423684521208487.
Proof. apply (lin3w48_pow.pow_lt lam2 (lin3w48_pow.lamU 0));[vm_compute;discriminate|vm_compute;discriminate|exact lin3w12_turn.lam2_up|vm_compute;reflexivity]. Qed.
Lemma meas_dn103 : 13*2^788470933716411228532589399975397116970894268949423684521208487<=lam2^21907122022245965211486467331375117678156439139635108400884347*(60*256*1021*1021*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992).
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.upN (13,0)) (1,788470933716411228532589399975397116970894268949423684521208487))
   (lin3w48_pow.mulD (lin3w48_pow.powD (lin3w48_pow.lamD 0) 21907122022245965211486467331375117678156439139635108400884347) (lin3w48_pow.dnN (60*256*1021*1021*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992,0)))).
 - apply lin3w48_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;vm_compute;discriminate| |].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
   + apply lin3w48_pow.UB_two. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.powD_ok;exact lin3w12_turn.lam2_dn|apply lin3w48_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Theorem meas103 : 5*256*1021*lin3e699_pin.measured 103 q103<2^pK 103 /\ 13*2^pK 103<=60*256*1021*1021*lin3e699_pin.measured 103 q103.
Proof.
 unfold lin3e699_pin.measured.
 assert (E:Z.of_nat (q103+2)=21907122022245965211486467331375117678156439139635108400884347) by (pose proof q103_val;lia).
 rewrite E,scale103,yq103. pose proof meas_up103 as A. pose proof meas_dn103 as B. clear E.
 set (z:=lam2^21907122022245965211486467331375117678156439139635108400884347) in *. clearbody z. set (a:=2^788470933716411228532589399975397116970894268949423684521208487) in *. clearbody a. lia.
Qed.
Lemma K103 : (7<=103)%nat. Proof. repeat constructor. Qed.
Theorem turn103 : lastTurn 103=q103.
Proof. exact (proj1 (lin3w24_turn35.cross_four_lean 103 p103 K103 (proj1 meas103) (proj2 meas103))). Qed.
Theorem stop103 : chooseStop 103 (lastTurn 103)=CrossFour /\ 13*2^pK 103<=60*256*1021*1021*lin3e699_pin.measured 103 (lastTurn 103).
Proof. rewrite turn103. exact (conj (proj2 (lin3w24_turn35.cross_four_lean 103 p103 K103 (proj1 meas103) (proj2 meas103))) (proj2 meas103)). Qed.
End Turn.
Module Root.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e695_law lin3e573_order lin3e259_index lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num lin3e695_law.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Definition a103 : nat := proj1_sig (lin3w57_num.big 10657451070894881984028402417607181901352908402073019405986076 eq_refl).
Lemma a103_val : Z.of_nat a103=10657451070894881984028402417607181901352908402073019405986076.
Proof. exact (proj2_sig (lin3w57_num.big 10657451070894881984028402417607181901352908402073019405986076 eq_refl)). Qed.
Lemma limit_number103 : paired^10657451070894881984028402417607181901352908402073019405986076*(5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992*N1)<=N2*2^788470933716411228532589399975397116970894268949423684521208487.
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.powU (lin3w48_pow.upN (paired,0)) 10657451070894881984028402417607181901352908402073019405986076) (lin3w48_pow.upN (5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992*N1,0)))
   (lin3w48_pow.mulD (lin3w48_pow.dnN (N2,0)) (1,788470933716411228532589399975397116970894268949423684521208487))).
 - apply lin3w48_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w12_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w48_pow.powU_ok;[exact lin3w12_root.paired_pos|exact lin3w12_root.paired_up].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.LB_const|apply lin3w48_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma over_number103 : (lam2*2^30+1)*2^788470933716411228532589399975397116970894268949423684521208487<=paired^10657451070894881984028402417607181901352908402073019405986076*(muL lam2*(cL20*4096*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992)).
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.upN (lam2*2^30+1,0)) (1,788470933716411228532589399975397116970894268949423684521208487))
   (lin3w48_pow.mulD (lin3w48_pow.powD (lin3w48_pow.dnN (paired,0)) 10657451070894881984028402417607181901352908402073019405986076) (lin3w48_pow.dnN (muL lam2*(cL20*4096*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992),0)))).
 - apply lin3w48_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;vm_compute;discriminate| |].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
   + apply lin3w48_pow.UB_two. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.powD_ok;exact lin3w12_root.paired_dn|apply lin3w48_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma over_alg p m c l w : (l+1)*w<=p*(m*c) -> 0<w -> l*w<p*m*c.
Proof. intros H W. rewrite <-Z.mul_assoc. lia. Qed.
Lemma pk64 : 64<=pK 103. Proof. rewrite Turn.scale103. vm_compute. discriminate. Qed.
Theorem root_limit103 : rootLimit 103 (2*a103).
Proof.
 apply full_limit. rewrite (proj1 (paid_pair a103)),a103_val.
 apply sharp_limit;[repeat constructor|exact pk64|apply Z.pow_nonneg;exact lin3w12_root.paired_pos|].
 unfold base_power. rewrite Turn.scale103,Turn.yq103.
 pose proof limit_number103 as L. rewrite Z.mul_assoc in L. exact L.
Qed.
Theorem root_over103 : ~rootLimit 103 (S (2*a103)).
Proof.
 apply (lin3w13_rootg.over_limit 103 _ Turn.K103 pk64);rewrite (proj2 (paid_pair a103)),a103_val.
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w12_root.paired_pos|vm_compute;discriminate].
 - unfold base_power. rewrite Turn.scale103,Turn.yq103.
   apply over_alg;[exact over_number103|apply Z.pow_pos_nonneg;[reflexivity|vm_compute;discriminate]].
Qed.
Theorem root_date103 : rootDate 103=S (2*a103).
Proof. exact (lin3w13_rootg.date_between 103 _ Turn.K103 root_limit103 root_over103). Qed.
Lemma root_value103 : Z.of_nat (rootDate 103)=21314902141789763968056804835214363802705816804146038811972153.
Proof. rewrite root_date103. pose proof a103_val. lia. Qed.
Lemma under_number103 : paired^10657451070894881984028402417607181901352908402073019405986076*((1000*lam2+1)*(5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992*N1))<=(31999*N2)*2^788470933716411228532589399975397116970894268949423684521208487.
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.powU (lin3w48_pow.upN (paired,0)) 10657451070894881984028402417607181901352908402073019405986076) (lin3w48_pow.upN ((1000*lam2+1)*(5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992*N1),0)))
   (lin3w48_pow.mulD (lin3w48_pow.dnN (31999*N2,0)) (1,788470933716411228532589399975397116970894268949423684521208487))).
 - apply lin3w48_pow.mulU_ok;[apply Z.pow_nonneg;exact lin3w12_root.paired_pos|vm_compute;discriminate| |].
   + apply lin3w48_pow.powU_ok;[exact lin3w12_root.paired_pos|exact lin3w12_root.paired_up].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.LB_const|apply lin3w48_pow.LB_two];vm_compute;discriminate.
 - vm_compute. reflexivity.
Qed.
Lemma toll_number103 : (lam2*2^37)*2^788470933716411228532589399975397116970894268949423684521208487<=paired^10657451070894881984028402417607181901352908402073019405986076*(3*muL lam2*(cL20*4096*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992)).
Proof.
 apply (lin3w48_pow.le_bounds _ _
   (lin3w48_pow.mulU (lin3w48_pow.upN (lam2*2^37,0)) (1,788470933716411228532589399975397116970894268949423684521208487))
   (lin3w48_pow.mulD (lin3w48_pow.powD (lin3w48_pow.dnN (paired,0)) 10657451070894881984028402417607181901352908402073019405986076) (lin3w48_pow.dnN (3*muL lam2*(cL20*4096*5468214535103357130655257252297200591863809241633496347345821770557738211312883483637972992),0)))).
 - apply lin3w48_pow.mulU_ok;[vm_compute;discriminate|apply Z.pow_nonneg;vm_compute;discriminate| |].
   + apply lin3w48_pow.UB_const. vm_compute. discriminate.
   + apply lin3w48_pow.UB_two. vm_compute. discriminate.
 - apply lin3w48_pow.mulD_ok;[apply lin3w48_pow.powD_ok;exact lin3w12_root.paired_dn|apply lin3w48_pow.LB_const;vm_compute;discriminate].
 - vm_compute. reflexivity.
Qed.
Lemma toll_alg p l c b w : b*w<=p*(3*l*c) -> b*w<=3*(p*l*c).
Proof. intro H. replace (3*(p*l*c)) with (p*(3*l*c)) by ring. exact H. Qed.
Lemma paired_ge : 31999<=paired^10657451070894881984028402417607181901352908402073019405986076.
Proof.
 refine (Z.le_trans _ (paired^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|].
 apply Z.pow_le_mono_r;[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Lemma under_alg p m y n u w : 31999<=p -> 0<=y*n -> p*((1000*m+1)*(y*n))<=31999*u*w -> (1000*(p*m)+31999)*y*n<=31999*(u*w).
Proof.
 intros P Yn H. replace (31999*(u*w)) with (31999*u*w) by ring. refine (Z.le_trans _ _ _ _ H). replace ((1000*(p*m)+31999)*y*n) with ((1000*(p*m)+31999)*(y*n)) by ring.
 replace (p*((1000*m+1)*(y*n))) with ((1000*(p*m)+p)*(y*n)) by ring. apply Z.mul_le_mono_nonneg_r;[exact Yn|lia].
Qed.
Theorem under103 : valueAt (lowD 103 3) (due 103 0%nat) (rootDate 103) (rootDate 103/2)<=lin3e9_unit.AP (upperP 103).
Proof.
 pose proof root_value103 as V. set (C:=rootDate 103) in *.
 assert (A:Z.of_nat (C/2)=10657451070894881984028402417607181901352908402073019405986076) by (rewrite Nat2Z.inj_div,V;reflexivity).
 assert (J:(C/2<=C)%nat) by (clear -A V;lia).
 assert (B:Z.of_nat (C-C/2)=10657451070894881984028402417607181901352908402073019405986076+1) by (rewrite Nat2Z.inj_sub by exact J;rewrite A,V;reflexivity).
 pose proof (gain_num lam2 C 10657451070894881984028402417607181901352908402073019405986076 1 ltac:(discriminate) ltac:(discriminate) A B) as G.
 rewrite Z.pow_1_r in G. fold paired in G.
 apply (lin3w27_under.under_ap_sharp 103 C (C/2) Turn.K103 pk64 J).
 unfold base_power. rewrite G,Turn.scale103,Turn.yq103.
 apply under_alg;[exact paired_ge|vm_compute;discriminate|exact under_number103].
Qed.
Theorem not_first103 : ~rootFirst 103 (rootDate 103).
Proof. exact (lin3w27_under.not_first 103 (rootDate 103) Turn.K103 under103). Qed.
Theorem full103 : lin3e696_last.rootFull 103 (rootDate 103).
Proof.
 apply (lin3w27_under.full_toll 103 _ Turn.K103 pk64).
 change (lin3e555_order.gainAt lam2 (rootDate 103) (lin3e259_index.markerAt 2 (rootDate 103))) with (increase (rootDate 103)).
 rewrite root_date103,(proj2 (paid_pair a103)),a103_val. unfold base_power. rewrite Turn.scale103,Turn.yq103.
 apply toll_alg. exact toll_number103.
Qed.
Theorem final103 : Z.of_nat (lin3e668_law.finalCall (rootDate 103))=5328725535447440992014201208803590950676454201036509702993035%Z.
Proof.
 pose proof root_value103 as V. unfold lin3e668_law.finalCall. revert V. generalize (rootDate 103). intros C V.
 rewrite Nat2Z.inj_div,Nat2Z.inj_sub by lia. rewrite V. reflexivity.
Qed.
Lemma root_big103 : (2*(8*103+64)<=rootDate 103)%nat.
Proof. apply Nat2Z.inj_le. rewrite root_value103. vm_compute. discriminate. Qed.
End Root.
Module Rows.
From Coq Require Import List ZArith.
Import ListNotations.
Definition us103 : list Z := [82520641833092802256241095929001655685375765420105575121522;20629620688997240927829327979688500029628534086194331642671;5157371437772881266424658563011008103802688468119329676592;1289340751055682266005445050806637150693515495202695542336;322335055989968791647410526993609628163686942918594693463;80583755761624420619894673751149435477435035659709993962;20145938425664434834134979850306337779717440945715723900;5036484574244755340979762280485041447590506409671380702;1259121141550479265827479166509958890896436661503982492;314780285261950468619132553580225125030787530512775015;78695071307633282918844156316362616175650612639489800;19673767826417424840026096375691152355708741843475071;4918441956573675216902172107405800946618968373864570;1229610489141501242156535979763598702360455688699381;307402622285255462909821288123994267816764244892240;76850655571306375250623281505349561978385628158199;19212663892826125657853817900521946168111082838099;4803165973206502154788329321283234060442675739599;1200791493301623709967387008219280434836916269436;300197873325405813196240794423692184939390082934;75049468331351446155584826253980950706221186654;18762367082837861092428995791498909826437847694;4690591770709465245203048274624957795983710375;1172647942677366309556749526578128858175671073;293161985669341577280186597764650302820290061;73290496417335394313234100448669956225512005;18322624104333848577882740800136700338954939;4580656026083462144444073680532250789900564;1145164006520865536109355200164192429047765;286291001630216384027234848792993715485228;71572750407554096006802215245245029385260;17893187601888524001700147751748544878435;4473296900472131000425011559214466690364;1118324225118032750106251303633449827011;279581056279508187526562726772727028901;69895264069877046881640675497204542982;17473816017469261720410168487052559853;4368454004367315430102542097560103967;1092113501091828857525635522877336240;273028375272957214381408880624790948;68257093818239303595352220150288790;17064273454559825898838055037202886;4266068363639956474709513759277637;1066517090909989118677378439817964;266629272727497279669344609954398;66657318181874319917336152488591;16664329545468579979334038122145;4166082386367144994833509530534;1041520596591786248708377382631;260380149147946562177094345655;65095037286986640544273586411;16273759321746660136068396600;4068439830436665034017099147;1017109957609166258504274784;254277489402291564626068693;63569372350572891156517171;15892343087643222789129290;3973085771910805697282320;993271442977701424320577;248317860744425356080142;62079465186106339020033;15519866296526584755006;3879966574131646188749;969991643532911547185;242497910883227886794;60624477720806971696;15156119430201742921;3789029857550435728;947257464387608929;236814366096902230;59203591524225555;14800897881056386;3700224470264094;925056117566021;231264029391503;57816007347873;14454001836966;3613500459239;903375114807;225843778699;56460944672;14115236165;3528809039;882202257;220550562;55137638;13784407;3446099;861522;215378;53842;13458;3362;838;207;49]%Z.
Theorem table103 : lin3w48_c_w12_level.levelT 103 96 788470933716411228532589399975397116970894268949423684521208487 5328725535447440992014201208803590950676454201036509702993035 5292954147161772451000595981315813452869776789344244491588602 1321021553826068985817936571633696235913894402749960919504457 330117117085846093855634066642932769868410148913697052701959 us103=true.
Proof. rewrite <-lin3w48_fast.level_eq,<-lin3xt5_base.levelN_ok. vm_cast_no_check (eq_refl true). Qed.
Theorem front103 : lin3w48_c_w12_level.fronts 330117117085846093855634066642932769868410148913697052701959 us103 96=lin3f27_link.F1.
Proof. vm_compute. reflexivity. Qed.
End Rows.
From Coq Require Import Arith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Local Open Scope nat_scope.
Theorem onehundredthree_from_entry src : c0 -[tm]->+ src -> lin3i22_rear.nextAt 98 96 false (lin3v05_end.Wk 99 96) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 99 97 false (lin3v05_end.Wk 100 97) dst.
Proof.
 exact (lin3x47_step.fold_four_full_step 98 96 src _ _ _ _ _ _ eq_refl eq_refl ltac:(repeat constructor) ltac:(discriminate)
   (proj1 Turn.stop103) (proj2 Turn.stop103) Root.pk64 Root.not_first103 Root.full103 Root.root_big103
   Turn.scale103 Root.final103 Rows.table103 Rows.front103).
Qed.
