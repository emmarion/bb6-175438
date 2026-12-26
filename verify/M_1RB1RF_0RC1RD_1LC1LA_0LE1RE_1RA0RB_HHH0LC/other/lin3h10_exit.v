From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e233_end lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e213_contact lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e20_asc lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e20_zone lin3e279_rows lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e233_pass lin3e233_train lin3e233_mark lin3e213_train lin3e38_lvk lin3h09_down lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition after_any q p b v dst l s m G :=
 let I:=atOdd q s G in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 afterTrain q p I l b v dst /\
 exists W Z u X,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\ Rep (lin3e233_end.after3 q p I b) W Z /\
 dst=cfgS (lin3e233_end.after3 q p I b) W l u ([S0]^^(N.to_nat Z) *> v) /\
 u+clS (lin3e233_end.after3 q p I b) W+N.to_nat Z=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p b).
Theorem odd_any q p b v Rt c l s m G :
 scales3 q p -> (p4 p<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stoppedOdd q (den Rt 0inf) c l s m G ->
 exists dst, c -[tm]->* dst /\ after_any q p b v dst l s m G.
Proof.
 intros A B E (H & M & ->). rewrite <-E.
 match goal with |- context [scene _ ?j ?l ?m ?h _] =>
   destruct (pass_any p b q s G j h A M H B l m v) as (dst & Run & Aft & Acc) end.
 exists dst. split;[exact Run|]. exact (conj M (conj Aft Acc)).
Qed.
Fixpoint crossed_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ after_any (S (Pnx P)) p b v0 dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>crossed_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Lemma spend_any q p I b : scales3 q p -> lin3e233_middle.middle q I -> evenRemainG q p I b<=b.
Proof.
 intros F M.
 pose proof (proj2 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z,z3;destruct F;lia)) as J.
 rewrite <-p4_eq in J. pose proof (base_range (3+z)).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. assert (2<=z) by (unfold z,z3;lia). lia.
Qed.
Lemma reserve_any q p I b : scales3 q p -> lin3e233_middle.middle q I ->
 (Z.of_nat b-8*p4 (3+z3 q p)<=Z.of_nat (evenRemainG q p I b))%Z.
Proof.
 intros F M.
 pose proof (proj1 (proj2 (train3_range _ _ _ F M))) as A.
 set (z:=z3 q p) in *.
 pose proof (base_range (3+z)) as C.
 pose proof (proj1 (cOv_spec (3+z))) as O.
 assert (Y:(p4 (3+z)=64*p4 z)%Z).
 { change (p4 (S (S (S z)))=64*p4 z)%Z. rewrite !fourS. lia. }
 pose proof (lin3e38_lvk.p4_lin (3+z) ltac:(unfold z,z3;lia)) as J. rewrite <-p4_eq in J.
 pose proof (four_pos z).
 cbv zeta in A. unfold evenRemainG,evenValueG. fold z. lia.
Qed.
Definition exitBoundG f b a t :=
 (p4 f<=4*Z.of_N (a-2))%Z /\ t<=b /\ (Z.of_nat b-8*p4 f<=Z.of_nat t)%Z.
Local Opaque after_any stoppedOdd left_labels measured_child thirdGap.
Theorem rows_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> (p4 p<=Z.of_nat b)%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->* dst /\ crossed_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (odd_any (S (Pnx (dP d))) p b v Rt c _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
