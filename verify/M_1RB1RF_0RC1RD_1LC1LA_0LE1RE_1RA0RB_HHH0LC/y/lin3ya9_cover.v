From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_levels lin3ya1_cond lin3ya7_rest lin3ya7_exit lin3ya3_z_xs4_line lin3ya3_lstop lin3h05_origin.
From L3 Require lin3e787_stop lin3e35_kap lin3xv3_lwin lin3xw6_chain lin3xw6_cover lin3ya9_lkid lin3ya9_lline lin3xv3_cover lin3ya8_z_xu1_kid lin3ya5_cover lin3xv1_kid lin3e699_guard lin3e699_pin lin3y03_kid lin3y03_num lin3xj2_pass.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e83_law lin3h92_meter lin3xv1_cover lin3xv1_kid lin3xv1_kidm lin3xw5_facts lin3xw5_cover lin3xw5_quad lin3xw5_use lin3ya9_lpass lin3ya9_lcover lin3ya9_kcover.
(* lin3ya9_cover: THE STOP COVERS OF THE CHILD AND OF THE LINE WITH THE CROSSFOUR GAP AS SMALL AS ON PINCH AND FOLD (lin3xw6_cover.GAP_four_chain):
   60/13 < R < 19208/4091 and the deficit chain of the head token does not land (lin3xw6_chain.chainF .. = None, a closed integer statement).
   Child: low_or_chain, kid_cover_chain (the good case StopM is a product over the kinds of root: read it with a root).
   Line: LINE_four_chain, line_stop_cover5, line_stop_kinds5, line_off_gaps5 (a machine step, or a gap, or what the root and rows leave).  The good case is lin3xw5_cover.LineGood, not lineExit alone.
   Exact integers, no test, no number width, no level cap.  Not a statement that the machine never halts. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation PKK k := (lin3e35_kap.PK k).
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK Yq lin3e35_kap.P0K lastTurnL measuredL.
Lemma low_stop k : (0<2^pK k)%Z -> lin3xv3_cover.GAP_four_low k -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossFour.
Proof.
 intros A0 (H1 & H2). cbv zeta in H1,H2. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 do 4 (match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end).
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
(* THE CHILD *)
Theorem low_or_chain n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3xv3_cover.GAP_four_low k ->
 lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Four (lastTurn k)) (lin3y03_kid.cbOf lin3y03_num.Four (PKK k)) \/ lin3xw6_cover.GAP_four_chain k.
Proof.
 intros k Kz K4 P64 G. pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P64;lia)) as A0.
 destruct (lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (lin3xv3_cover.lateT k))) as [es|] eqn:F.
 2:{ right. exact (conj G F). }
 left. destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). pose proof (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F) as W.
 exact (lin3ya9_lkid.late_kid n z e0 es' Kz K4 W (low_stop k A0 G) (proj1 G) P64).
Qed.
Theorem kid_cover_chain n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ KID_two k \/ lin3xw6_cover.GAP_four_chain k \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. destruct (kid_cover_four n z Kz K4 P64) as [H|[H|[H|H]]];fold k in H;[tauto|tauto| |tauto].
 destruct (low_or_chain n z Kz K4 P64 H) as [S|S];[left;do 2 eexists;exact S|tauto].
Qed.
(* THE LINE *)
Definition LINE_four_chain (k:nat) : Prop :=
 LINE_four_low k /\ lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (lin3ya9_lline.lateL k))=None.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma low_spec : LINE_four_low k -> lin3e787_stop.stopSpec k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) lin3e787_stop.CrossFour.
Proof.
 intros (B1 & B2). cbv zeta in B1,B2. refine (lin3xj2_pass.four_spec N ltac:(clear - K9;lia) (FD N K9) (YP N K9) _ _);pose proof (YP N K9) as P;revert P B1 B2;generalize (measuredL k (lastTurnL k)) (2^pK k)%Z;clear;intros;lia.
Qed.
Theorem line_low_or_chain : LINE_four_low k -> lin3ya3_z_xs4_line.LinePass N \/ LINE_four_chain k.
Proof.
 intro G. destruct (lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k (lin3ya9_lline.lateL k))) as [es|] eqn:F.
 2:{ right. exact (conj G F). }
 left. destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). pose proof (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F) as W.
 exact (lin3ya9_lline.line_late N e0 es' K9 K41 (FD N K9) (low_spec G) (proj1 G) W).
Qed.
Theorem line_stop_cover5 : LineGood N \/ LINE_two k \/ LINE_four_chain k \/ LINE_quad k \/ LINE_lean k.
Proof. pose proof (line_stop_cover4 N K9 K41) as C. pose proof line_low_or_chain as F. unfold LineGood in *. tauto. Qed.
Theorem line_stop_kinds5 : lin3ya3_lstop.LineStopAt N \/ LINE_two k \/ LINE_four_chain k \/ LINE_quad k.
Proof.
 pose proof (line_stop_kinds4 N K9 K41) as C. pose proof line_low_or_chain as F.
 assert (Ps:lin3ya3_z_xs4_line.LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). tauto.
Qed.
End Line.
Definition lineGap5 (k:nat) : Prop := LINE_two k \/ LINE_four_chain k \/ LINE_quad k \/ LINE_lean k.
Theorem line_off_gaps5 GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGap5 k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop_cover5 (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGap5. tauto.
Qed.
