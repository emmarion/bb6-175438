From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_up lin3e252_class lin3e39_inst lin3e39_link lin3e40_w4 lin3e254_affine lin3e253_space lin3e254_series.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift_add4 ka n m r :
 vL (lamT 2) ((kapT ka 2)) (shift4 ka (m+n) r)=
 (lamT 2)^Z.of_nat m*vL (lamT 2) ((kapT ka 2)) (shift4 ka n r).
Proof.
 induction m as [|m IH].
 - rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - change (vL (lamT 2) ((kapT ka 2)) (scG (lamT 2) ((kapT ka 2)) (shift4 ka (m+n) r)) =
     (lamT 2)^Z.of_nat (S m)*vL (lamT 2) ((kapT ka 2)) (shift4 ka n r)).
   rewrite vL_scG,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite Z.mul_assoc. reflexivity.
Qed.
Lemma series_cap4 ka r h n rs :
 series4 ka r h -> (length rs+n<=h)%nat ->
 capS (lamT 2) ((kapT ka 2)) (M4K ka) (shift4 ka n r) rs.
Proof.
 intros S0a L. set (m:=length rs) in *.
 pose proof (proj2 (S0a _ L)) as C.
 pose proof (proj2 (proj2 (proj1 (S0a n ltac:(lia))))) as A.
 unfold capS in C |- *. cbn [length] in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 rewrite shift_add4 in C.
 fold m. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;
   [apply Z.pow_nonneg;pose proof (lamT_ge 2);lia|exact C]].
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. apply Z.mul_le_mono_nonneg_r;[exact A|].
 apply Z.pow_le_mono_l. split;vm_compute;discriminate.
Qed.
Definition aligned4 ka d st :=
 pre4 ka st /\ First (ka+9) (c4h ka) (lamT 2) ((kapT ka 2)) (lo4K ka) d (rsOf st).
Lemma align4 ka d st :
 allows4 ka (scG (lamT 2) ((kapT ka 2)) d) ->
 pre4 ka st -> (match rsOf st with []=>True | x::_=>x=d end) ->
 aligned4 ka (scG (lamT 2) ((kapT ka 2)) d) st.
Proof.
 intros ((M & B & V) & _) P H. split;[exact P|].
 split;[exact M|]. split;[exact B|].
 destruct (rsOf st) as [|x tl];[exact V|]. rewrite H. reflexivity.
Qed.
