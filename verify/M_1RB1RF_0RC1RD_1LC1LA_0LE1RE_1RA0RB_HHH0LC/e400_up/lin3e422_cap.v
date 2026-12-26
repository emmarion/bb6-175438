From L3 Require lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e216_room lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e116_abs lin3e214_end lin3e213_train lin3e401_first lin3e401_scale lin3e126_foldz lin3e402_end lin3e402_gate lin3e402_band lin3e402_finish lin3e403_walk lin3e242_fall lin3e197_span lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_ceiling q x p j b :
 let z:=sizeD q x in let y:=p+S z in
 scales3 q x -> far_scale z p ->
 (Z.of_nat j<=8*p4 q)%Z -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 (Z.of_nat (j+trainMass (S (S x))+14+b+trainMass (S (S p))+10)<=p4 y)%Z.
Proof.
 intros z y Scale Far J B.
 assert (D:q+4<=y /\ S (S x)+4<=y /\ S (S p)+4<=y /\ z3 q x+4<=y /\ 5<=y).
 { unfold y,z,sizeD,z3,scales3,far_scale in *. lia. }
 assert (E:forall k,k+4<=y -> (256*p4 k<=p4 y)%Z).
 { intros k L. pose proof (compare_p4 _ _ L). rewrite p4plus in H.
   change (p4 4) with 256%Z in H. lia. }
 pose proof (E q ltac:(lia)). pose proof (E (S (S x)) ltac:(lia)).
 pose proof (E (S (S p)) ltac:(lia)). pose proof (E (z3 q x) ltac:(lia)).
 pose proof (mass_formula (S (S x))). pose proof (mass_formula (S (S p))).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 unfold scales3,far_scale in *. lia.
Qed.
Lemma train_bounds q p I l B dst :
 far_scale q p -> enoughV q p I -> bres I=1 -> (Z.of_nat (B+10)<=p4 (p+S q))%Z ->
 outcome true (p+S q) (trv p (pairV q p I)) l B dst ->
 exists X, dst=died (p+S q) l X /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S (p+S q)))%Z.
Proof.
 intros Scale E M Cap (X & Eq & Pay). exists X. split;[exact Eq|].
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (_ & A1).
 unfold weightV in High. rewrite M in High. cbn [Nat.eqb] in High.
 set (y:=p+S q) in *. set (t:=trv p (pairV q p I)) in *.
 pose proof (four_pos p).
 assert (C: (0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold oneEnd in Pay. rewrite !fourS in Pay |- *. lia.
Qed.
Lemma bounded_return q e p b I j l dst :
 scales3 q (e-2) -> lin3e233_middle.middle q I ->
 far_scale (sizeD q (e-2)) p -> (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 (Z.of_nat j<=8*p4 q)%Z -> b mod 4=1 -> paid_out q e p I b j l dst ->
 let y:=p+S (sizeD q (e-2)) in
 exists X, dst=exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S y))%Z.
Proof.
 intros Scale Middle Far Top J One H y.
 pose proof (enough_train q e I b p Scale Middle Far Top) as E.
 assert (M:bres (valueD (e-2) I-Z.of_nat b)=1).
 { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)). lia. }
 unfold paid_out in H. cbv zeta in H. rewrite One in H.
 destruct (train_bounds _ _ _ _ _ _ Far E M (train_ceiling _ _ _ _ _ Scale Far J Top) H) as (X & Eq & Price).
 exists X. split.
 - fold y in Eq. rewrite Eq. unfold died,exit4,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - fold y in Price. split;[pose proof (four_pos (S (S y)));lia|exact Price].
Qed.
