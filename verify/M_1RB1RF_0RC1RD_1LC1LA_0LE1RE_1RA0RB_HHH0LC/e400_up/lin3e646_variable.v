From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e592_base lin3e27_geo lin3e39_inst lin3e508_dist lin3e555_order lin3e579_speed lin3e584_row lin3e592_square lin3e592_size lin3e592_gain lin3e591_affine lin3e591_orbit lin3e592_seed lin3e581_low lin3e581_words lin3e592_bounds lin3e592_limit lin3e592_word lin3e9_inv lin3s7_blk lin3e592_space lin3e267_law lin3e581_range lin3e592_last lin3e580_digit lin3e592_landing lin3e269_low lin3e592_marker lin3e39_ncfz lin3e592_room lin3e270_range lin3e580_sound lin3e581_prices lin3e644_coeff lin3e645_formula lin3e645_use lin3e645_close lin3e644_drive lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Lemma coef_range z : 1<=coefAt z<=p4 (4*area z).
Proof.
 destruct (proj1 (coef_ok z)) as [L U].
 exact (conj L (Z.le_trans _ _ _ U (proj2 (square_adjustment z)))).
Qed.
Theorem mark_div z u j : (j<=u/2)%nat -> (p4 (lock z u)|markFactor coefAt z u j).
Proof.
 intro H. set (i:=S (rowIndex z)).
 assert (B:(p4 (u/2*speed i)|lamT i^Z.of_nat (u-j))).
 { pose proof (Nat.Div0.mul_div_le u 2).
   destruct (scale_fours i) as [q E]. rewrite <-p4_eq in E.
   rewrite quad_times. exists (q^Z.of_nat (u/2)*lamT i^Z.of_nat (u-j-u/2)).
   replace (Z.of_nat (u-j)) with (Z.of_nat (u/2)+Z.of_nat (u-j-u/2)) by lia.
   rewrite Z.pow_add_r,E,Z.pow_mul_l by lia. ring. }
 unfold lock,markFactor,gainAt. fold i.
 rewrite Nat.mul_add_distr_l,Nat.mul_1_r,(Nat.mul_comm (speed i)),quad_plus.
 destruct B as [b D]. destruct (proj2 (proj2 (coef_ok z))) as [a A]. fold i in A.
 exists (muL (lamT i)^Z.of_nat j*b*a). rewrite A,D. ring.
Qed.
Theorem pair_div z u : (p4 (lock z u)|pairFactor coefAt z u).
Proof.
 unfold pairFactor. apply Z.divide_add_r;[|apply Z.divide_mul_r].
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S u) ltac:(lia))) (mark_div z _ _ (le_n _))).
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S (S u)) ltac:(lia))) (mark_div z _ _ (le_n _))).
Qed.
Theorem mark_size z u j : (j<=u)%nat ->
 1<=markFactor coefAt z u j<=p4 (widthAt z u).
Proof.
 intro J. unfold widthAt. rewrite Nat.mul_add_distr_r.
 exact (range_product _ _ _ _ (square_gain (S (rowIndex z)) u j J) (coef_range z)).
Qed.
Theorem pair_size z u : 1<=pairFactor coefAt z u<=p4 (envelope z u).
Proof.
 assert (A:forall n,(n/2<=n)%nat) by (intro n;pose proof (Nat.Div0.mul_div_le n 2);lia).
 pose proof (mark_size z (S u) _ (A _)).
 pose proof (mark_size z (S (S u)) _ (A _)).
 pose proof (quad_le _ _ (width_le z (S u) (S (S u)) ltac:(lia))).
 unfold pairFactor,envelope. rewrite quad_plus. change (p4 2) with 16. lia.
Qed.
Theorem factor_size z u j : (j<=u)%nat ->
 1<=markFactor coefAt z u j<=p4 (envelope z u).
Proof.
 intro J. destruct (mark_size z u j J) as [A B]. split;[exact A|].
 refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
 unfold envelope. pose proof (width_le z u (S (S u)) ltac:(lia)). lia.
Qed.
Theorem corrected_affine k z u j :
 (1<=k)%nat ->
 let f:=markFactor coefAt z u j in
 15*corrected coefAt k z u j=lowTerm z f+p4 k*highTerm z f.
Proof.
 intro K. unfold corrected,lowTerm,highTerm,impulse. cbv zeta.
 rewrite Z.mul_add_distr_l,target_affine,(delta_exact coefAt coef_ok) by exact K. ring.
Qed.
Theorem corrected_hit_affine k z u :
 (1<=k)%nat ->
 let f:=pairFactor coefAt z u in let i:=rowIndex z in
 15*correctedHit coefAt k z u=(5*constantPart i+285+87*f)+p4 k*(5*basePart i+30*f).
Proof.
 intro K. unfold correctedHit,lastShift,pairFactor. cbv zeta.
 assert (E:forall v:Z,15*(4*v)=4*(15*v)) by (intro;ring).
 rewrite !Z.mul_add_distr_l,E,!corrected_affine by exact K.
 unfold lowTerm,highTerm. ring.
Qed.
Theorem marker_ok k z u j y :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 Z.of_N y=corrected coefAt k z u j -> okW (lowW y (testWidth k z u)).
Proof.
 intros I0 J H E. pose proof (base_room z u) as D.
 pose proof (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) as F.
 apply (credit_full y z u k 1 0 (markFactor coefAt z u j) H).
 - unfold smallShift. split;[lia|]. split;[lia|intros [v V];lia].
 - split;[exact (mark_div z u j J)|lia].
 - exists (highTerm z (markFactor coefAt z u j)). unfold seedValue. rewrite E,corrected_affine by lia.
   unfold lowTerm. ring.
 - intros q Q. exact (seed_marker k _ y q ltac:(lia) I0 Q).
Qed.
Lemma child_word k z u y a d b q :
 let h:=testWidth k z u in
 (lock z u<=k)%nat -> companion a d -> -2<=b<=1 -> a=5*b ->
 Z.of_N y=b*correctedHit coefAt k z u+(d-19*b)+q*mZ h ->
 okW (lowW y h).
Proof.
 intros h H C B A E. pose proof (base_room z u) as D.
 apply (credit_full y z u k a d (b*pairFactor coefAt z u) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
    (split;[lia|split;[lia|intros [v V];lia]]).
 - split;[apply Z.divide_mul_r,pair_div|pose proof (pair_size z u);nia].
 - assert (L:(k<=S h)%nat) by (unfold h,testWidth;lia).
   destruct (quad_div _ _ L) as [w W]. rewrite (p4_eq (S h)) in W. fold (mZ h) in W.
   exists (b*(5*basePart (rowIndex z)+30*pairFactor coefAt z u)+15*q*w).
   pose proof (corrected_hit_affine k z u ltac:(lia)) as G.
   rewrite E,W,A. unfold seedValue.
   replace (15*(b*correctedHit coefAt k z u+(d-19*b)+q*(w*p4 k))) with
    (b*(15*correctedHit coefAt k z u)+15*(d-19*b)+15*q*(w*p4 k)) by ring.
   rewrite G. ring.
 - intros r R. exact (shifted_clear a d k (rowIndex z) y (seedWidth (rowIndex z)) r ltac:(lia) ltac:(unfold rowIndex;lia)
    C ltac:(unfold seedWidth;lia) R).
Qed.
Lemma marker_shape k z u j :
 15*(corrected coefAt k z u j-target k (rowIndex z))=markFactor coefAt z u j*impulse k.
Proof. unfold corrected. rewrite (delta_exact coefAt coef_ok). ring. Qed.
Lemma pair_shape k z u :
 15*(correctedHit coefAt k z u-bill k (rowIndex z))=pairFactor coefAt z u*impulse k.
Proof.
 unfold correctedHit,lastShift,bill,pairFactor.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc.
 rewrite <-!marker_shape. ring.
Qed.
Lemma hit_size k z u :
 let i:=rowIndex z in let h:=testWidth k z u in
 (lock z u<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=correctedHit coefAt k z u /\
 8*correctedHit coefAt k z u<p4 (S h).
Proof.
 intros i h H. pose proof (base_room z u).
 destruct (width_margin k z u H) as (_ & _ & T & B).
 pose proof (correction_size k z u _ (pair_size z u)) as [D U].
 pose proof (pair_shape k z u) as E. pose proof (bill_lower k i ltac:(lia)) as L.
 unfold bill in L,E. fold h i in B,E,U,T. rewrite quad_step. lia.
Qed.
Lemma child_suffix k z u :
 let x:=correctedHit coefAt k z u in x mod 64=43 \/ x mod 64=11.
Proof.
 intro x. pose proof (base_room z u) as B.
 rewrite (shifted_last x _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (pair_div z u)) (pair_shape k z u)).
 unfold bill. rewrite target_digit. destruct z;[left|right];reflexivity.
Qed.
Lemma corrected_suffix k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat ->
 corrected coefAt k z u j mod 16=8.
Proof.
 intros I0 J. pose proof (base_room z u) as B.
 pose proof (shifted_last _ _ _ (lock z u) ltac:(lia)
   (Z.divide_mul_l _ _ _ (mark_div z u j J)) (marker_shape k z u j)) as E.
 destruct (target_suffix k _ I0) as [q Q].
 rewrite Q in E. rewrite !Z.mod_eq in * by lia. lia.
Qed.
Lemma marker_bound k z u j :
 (j<=u/2)%nat -> (lock z u<=k)%nat ->
 0<=corrected coefAt k z u j /\ 4*corrected coefAt k z u j+20<p4 (testWidth k z u).
Proof.
 intros J H. destruct (width_margin k z u H) as (_ & _ & T & U).
 pose proof (marker_shape k z u j).
 pose proof (correction_size k z u _
    (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia))) as [A B]. lia.
Qed.
Theorem early_marker k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 markCert coefAt k z u j.
Proof.
 intros I0 J H. set (i:=rowIndex z) in *.
 destruct (width_margin k z u H) as (A & B & _).
 pose proof (base_room z u).
 destruct (marker_bound k z u j J H) as [L U].
 pose proof (corrected_suffix k z u j I0 J) as R.
 pose proof (marker_ok k z u j (Z.to_N (corrected coefAt k z u j)) I0 J H
   (Z2N.id _ L)) as O.
 assert (E:rowClass z=ucb3) by (destruct z;[unfold i,rowIndex in I0;lia|reflexivity]).
 exists (testWidth k z u). split;[exact (proj1 (test_room k z u H))|].
 rewrite E. fold i in A,B.
 split.
 - exact (slide_landing k i (testWidth k z u) (corrected coefAt k z u j) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) R O).
 - intro. exact (slide_merge _ _ _ A ltac:(lia) L U R O).
Qed.
Local Open Scope N_scope.
Lemma child_last k z u y h :
 Z.of_N y=correctedHit coefAt k z u -> 8*y<4^N.of_nat (S h) ->
 ((y+1) mod 64=44 \/ (y+1) mod 64=12) /\ (4^N.of_nat (S h)-(2*y+2)) mod 4=0.
Proof.
 intros E U.
 assert (R:y mod 64=43 \/ y mod 64=11).
 { destruct (child_suffix k z u) as [R|R];[left|right];apply N2Z.inj;
   rewrite N2Z.inj_mod,E;exact R. }
 pose proof (N.div_mod y 64 ltac:(lia)) as V.
 split.
 - rewrite N.Div0.add_mod by lia. destruct R as [-> | ->];[left|right];reflexivity.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in U |- *.
   symmetry. destruct R;[apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-22))|
   apply (N.mod_unique _ _ (4^N.of_nat h-32*(y/64)-6))];lia.
Qed.
Lemma child_words k z u y :
 let h:=testWidth k z u in let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 (lock z u<=k)%nat -> Z.of_N y=correctedHit coefAt k z u -> 8*y<M -> 2<=y ->
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros h M a H E U L.
 assert (D:Z.of_N M=mZ h) by apply powN.
 assert (B:a+2*y+2=M) by (unfold a;lia).
 fold h in D. split.
 - apply (child_word k z u _ 5 24 1 0 H (or_introl (conj eq_refl eq_refl)) ltac:(lia) eq_refl).
   fold h. lia.
 - split.
   + apply (child_word k z u _ (-10) (-40) (-2) 1 H
       (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
   + apply (child_word k z u _ (-10) (-44) (-2) 1 H
       (or_intror (or_intror (conj eq_refl eq_refl))) ltac:(lia) eq_refl). fold h. lia.
Qed.
Theorem early_child k z u :
 (lock z u<=k)%nat -> childCert coefAt k z u.
Proof.
 intro H. set (i:=rowIndex z). set (h:=testWidth k z u).
 exists h,h,0%nat. split;[exact (proj1 (test_room k z u H))|].
 set (y:=Z.to_N (correctedHit coefAt k z u)).
 destruct (hit_size k z u H) as [L U]. fold i h in L,U.
 assert (E:Z.of_N y=correctedHit coefAt k z u) by (unfold y;rewrite Z2N.id;lia).
 assert (B:Z.of_N (4^N.of_nat (S h))=mZ h) by apply powN.
 rewrite p4_eq in U. fold (mZ h) in U.
 rewrite Z.mod_small by lia. fold y.
 assert (T:8*y<4^N.of_nat (S h)) by lia.
 destruct (child_last k z u y h E T) as [A D].
 destruct (child_words k z u y H E T ltac:(lia)) as (F & G & J).
 destruct (width_margin k z u H) as ([W R] & V & _).
 fold h i in W,R,V.
 assert (Q:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 change (allGate (childN k i) h h 0 y=true).
 apply (both_prices (childN k i) h h y);try assumption;unfold childN in *;lia.
Qed.
End VariablePrice.
Theorem early_uniform : earlyCases.
Proof.
 intros f F k z u Z0 H. split.
 - intros j J. exact (early_marker f F k z u j ltac:(unfold rowIndex;lia) J H).
 - exact (early_child f F k z u H).
Qed.
Theorem row_tests k : depthTests k.
Proof. exact (all_tests k early_uniform). Qed.
