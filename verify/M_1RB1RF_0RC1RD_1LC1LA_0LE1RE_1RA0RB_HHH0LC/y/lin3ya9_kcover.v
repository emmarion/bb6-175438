From BusyCoq Require BB62 TM.
From L3 Require lin3ya0_width lin3e787_stop lin3e35_kap lin3xv3_site lin3ya9_kid lin3ya9_test lin3xv3_cover lin3ya8_z_xu1_kid lin3ya5_cover lin3xv1_cover lin3xv1_kid lin3e699_guard lin3e699_pin.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e83_law lin3xv1_cover lin3xv1_kid lin3xv1_kidm.
(* lin3ya9_kcover: THE CHILD'S STOP COVER WITH GAP_four CUT TO 60/13 < R < 19208/4091 (lin3xv3_cover.GAP_four_low, the same condition as on pinch and fold), by lin3ya9_kid.cross_kid.
   four_or_low takes ONE gap of a cover, so it goes with any later cover of the child (lin3ya5_cover, lin3xw2_cover).
   StopM is a product of three parts, one for each kind of root (KidStop, KidStopO, StopAny); on a root of none of them it says nothing: read it with a root.
   Exact integers, no test, no number width, no level cap.  Not a statement that the machine never halts. *)
Local Open Scope nat_scope.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK.
Theorem four_or_low n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> GAP_four k ->
 lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four (lastTurn k)) (lin3y03_kid.cbOf lin3y03_num.Four (lin3e35_kap.PK k)) \/ lin3xv3_cover.GAP_four_low k.
Proof.
 intros k Kz K4 P64 (H1 & H2). destruct (Z_lt_le_dec (4091*2^pK k) (19208*(1021*256*1021*lin3e699_pin.measured k (lastTurn k)))) as [L|L];[right;exact (conj H1 L)|left].
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P64;lia)) as A0.
 exact (lin3ya9_kid.cross_kid n z Kz K4 P64 (lin3ya9_test.drop_four k _ A0 (conj L H2)) (conj L H2)).
Qed.
Theorem kid_cover_four n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ KID_two k \/ lin3xv3_cover.GAP_four_low k \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. destruct (lin3ya5_cover.kid_cover_quad n z Kz K4 P64) as [H|[H|[H|H]]];fold k in H;[tauto|tauto| |tauto].
 destruct (four_or_low n z Kz K4 P64 H) as [S|S];[left;do 2 eexists;exact S|tauto].
Qed.
