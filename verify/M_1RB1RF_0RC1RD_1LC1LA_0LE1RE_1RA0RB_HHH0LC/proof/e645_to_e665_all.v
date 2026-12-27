(* 8 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e110_to_h08_path e185_to_e650_third e224_to_e483_uniform e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e267_to_e581_range e269_to_e581_low e27_to_e28_merge e30_to_e40_chk e313_to_e593_input e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e426_to_f44_endv e437_to_e566_core e445_to_i49_final e491_to_e706_join
 e503_to_e538_tests e516_to_e715_compare e544_to_h24_row e547_to_h17_limit e565_to_exv_law e580_to_e581_gate e581_middle_to_words e585_to_e684_depth
 e586_to_e762_edge e589_to_e622_adj e630_to_e674_lift e644_to_e648_wide e645_to_x17_dig e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e645_use.
Import lin3e35_kap lin3e39_inst lin3e41_tow lin3e555_order lin3e573_order lin3e579_speed lin3e584_row lin3e9_inv lin3e570_row lin3e573_land
 lin3e591_tests lin3e15_cross lin3e15_ucls lin3e28_merge lin3e503_direct lin3e580_sound lin3e591_land lin3e591_merge lin3e581_paid lin3e267_landing
 lin3e27_geo lin3e579_sync lin3e644_row lin3e644_width lin3e644_coeff lin3e645_formula.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma row_mod4 k z r u j :
 (60<=k)%nat -> (z<=k)%nat -> deep_div (S (rowIndex z)) (capital (profile k z) r) -> (j<=u)%nat ->
 valueAt (profile k z) r u j mod 4=3.
Proof.
 intros K H V L. set (i:=rowIndex z). set (d:=profile k z).
 assert (B:(2*S 0<=PbK k)%nat) by (pose proof (bound5 k ltac:(lia));lia).
 rewrite <-(cT_mod4 k ltac:(lia) (S i)).
 apply (cancel_value d _ 0 _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k 0 (S i) ltac:(lia) B).
 - rewrite mass_mark by (exact (proj1 (profile_ok _ _ K H)) || exact L).
   unfold gainAt. rewrite <-Z.mul_assoc.
   assert (U:(1<=speed (S i)*(u-j)+2*speed (S i))%nat).
   { (apply Nat.le_trans with (m:=(2*speed (S i))%nat);[unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia|apply Nat.le_add_l]). }
   pose proof (div_width (S i) _ (u-j) 0 V U) as A.
   change ((dlam d^Z.of_nat (u-j)*capital d r) mod mZ 0=0) in A.
   rewrite Z.mul_mod,A,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos 0);lia). reflexivity.
Qed.
Section VariablePrice.
Variable coefAt : nat -> Z.
Hypothesis coef_ok : forall z, coeff z (coefAt z).
Local Open Scope nat_scope.
Definition markCert k z u j :=
 let P:=dP (profile k z) in let X:=corrected coefAt k z u j in
 exists h, roomAt k h /\ WokG X (rowClass z) P h 3=true /\
 (j=u/2 -> mwin false P h h (mergeCode X h)=true).
Definition childCert k z u :=
 let P:=dP (profile k z) in
 exists a h t, roomAt k h /\
 allGate (2*S P+2) a h t (Z.to_N (correctedHit coefAt k z u mod mZ h))=true.
Lemma one_mark k r b z u j :
 let d:=profile k z in let v:=valueAt d r u j in
 60<=k -> z<=k -> rowFacts k z r b (coefAt z) ->
 j<=u/2 -> (dlo d<=v<=dM d)%Z -> markCert k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) v).
Proof.
 intros d v K Z0 P J B (h & [H W] & F & M).
 assert (U:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (plain_marker coefAt coef_ok k r b z u j h K P H W Z0 U) as E.
 pose proof (proj1 (proj2 (profile_ok k z K Z0))) as R.
 pose proof (corrected_land (dP d) (rowClass z) h (corrected coefAt k z u j) v
    R (profile_class z) B (row_mod4 k z r u j K Z0 (proj1 (proj2 (proj1 P))) U) E F) as T.
 split;[exact T|intro Q].
 exact (corrected_merge k z h (corrected coefAt k z u j) v K Z0 W B T E (M Q)).
Qed.
Lemma one_child k r b z u :
 let d:=profile k z in
 60<=k -> z<=k -> rowFacts k z r b (coefAt z) ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) -> childCert k z u ->
 accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 P F (a & h & t & [H W] & G).
 pose proof (plain_hit coefAt coef_ok k r b z u h K P H W Z0
    (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia))) as E.
 pose proof (proj1 (row_hit d r u (proj2 (profile_ok k z K Z0)) (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 P))))))) F)) as B.
 exists a,h,t. rewrite <-E in G. fold d in G.
 assert (Q:Z.to_N (hitAt d r u mod mZ h)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S h))%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact B;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite Q in G. exact G.
Qed.
End VariablePrice.
End lin3e645_use.

Module lin3e645_close.
Import lin3e584_row lin3e591_orbit lin3e570_row lin3e587_inside lin3e644_row lin3e644_transfer lin3e644_coeff lin3e644_drive lin3e645_wide
 lin3e645_align lin3e592_limit lin3e592_base lin3e642_pay lin3e645_use lin3e592_gain lin3e591_adjust.
Local Opaque rowFund rowFacts markCert childCert.
Definition earlyCases :=
 forall f:nat->Z,(forall z,coeff z (f z)) ->
 forall k z u,2<=z -> lock z u<=k ->
 (forall j,j<=u/2 -> markCert f k z u j) /\ childCert f k z u.
Lemma with_coeff z A :
 coeff z A -> exists f:nat->Z, (forall i,coeff i (f i)) /\ f z=A.
Proof.
 intro V. exists (fun i=>if Nat.eq_dec i z then A else adjustment i).
 split;[intro i;destruct (Nat.eq_dec i z) as [->|N];[exact V|]|destruct (Nat.eq_dec z z);congruence].
 split;[split;[exact (proj1 (square_adjustment i))|apply Z.le_refl]|].
 exact (conj (adjustment_fifteen i) (start_div i)).
Qed.
Lemma all_scans k z a r A :
 earlyCases -> 2<=z -> k=z+a+6 -> rowFacts k z r a A ->
 forall u,u<visits_left a -> rowFund (profile k z) r u.
Proof.
 intros Test Z0 K H u U.
 destruct (le_dec (lock z u) k) as [L|L].
 2:{ exact (aligned_fund k z u r a ltac:(lia) ltac:(lia) (proj1 H) U ltac:(lia)). }
 destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
 pose proof (base_room z u). assert (J:60<=k) by lia.
 destruct (all_profiles k z ltac:(lia) ltac:(lia)) as (D & R & _).
 unfold visits_left in U.
 pose proof (provision_bounds k z r a ltac:(lia) (proj1 H) D) as W.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 H))))))) as Pos.
 apply (fund_inside _ _ _ u D R Pos W ltac:(lia)).
 pose proof (fun j (I:j<=u/2)=> one_mark f B k r a z u j J ltac:(lia) H I
   (mark_in_range _ _ _ u j D Pos W ltac:(lia) I)
   (proj1 (Test f B k z u Z0 L) j I)) as All.
 split;[intros j I;exact (proj1 (All j I))|exact (proj2 (All _ (le_n _)) eq_refl)].
Qed.
Theorem all_tests k : earlyCases -> depthTests k.
Proof.
 intros Test z a r A Z0 K H.
 pose proof (all_scans k z a r A Test Z0 K H) as F. split;[exact F|].
 intros u U.
 assert (G:forall v,S u<=v<=u+3 -> rowFund (profile k z) r v) by
    (intros v Y;exact (F v ltac:(lia))).
 destruct (le_dec (lock z u) k) as [L|L].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
   pose proof (base_room z u).
   exact (one_child f B k r a z u ltac:(lia) ltac:(lia) H G (proj2 (Test f B k z u Z0 L))).
 - exact (aligned_gate k z r a u ltac:(lia) ltac:(lia) (proj1 H) ltac:(lia) G).
Qed.
End lin3e645_close.

Module lin3e646_variable.
Import lin3e592_base lin3e27_geo lin3e39_inst lin3e508_dist lin3e555_order lin3e579_speed lin3e584_row lin3e592_square lin3e592_size lin3e592_gain
 lin3e591_affine lin3e591_orbit lin3e592_seed lin3e581_low lin3e581_words lin3e592_bounds lin3e592_limit lin3e592_word lin3e9_inv lin3s7_blk
 lin3e592_space lin3e267_law lin3e581_range lin3e592_last lin3e580_digit lin3e592_landing lin3e269_low lin3e592_marker lin3e39_ncfz lin3e592_room
 lin3e270_range lin3e580_sound lin3e581_prices lin3e644_coeff lin3e645_formula lin3e645_use lin3e645_close lin3e644_drive lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
    (split;[(clear;lia)|split;[(clear;lia)|intros [v V];(clear - V;lia)]]).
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
 rewrite Q in E. rewrite !Z.mod_eq in * by (clear;lia). lia.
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
 destruct (child_words k z u y H E T ltac:(clear - A D E L T h i y;lia)) as (F & G & J).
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
End lin3e646_variable.

Module lin3e648_mark.
Import lin3e41_tow lin3e573_order lin3e584_row lin3e591_orbit lin3e15_ucls lin3e503_direct lin3e644_row lin3e644_coeff lin3e592_limit lin3e592_base
 lin3e645_use lin3e592_gain lin3e591_adjust lin3e645_close lin3e646_variable lin3e593_mark lin3e593_merge lin3e592_room.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital.
Lemma initial_coeff z : coeff z (adjustment z).
Proof.
 split;[split;[exact (proj1 (square_adjustment z))|apply Z.le_refl]|].
 exact (conj (adjustment_fifteen z) (start_div z)).
Qed.
Lemma early_marks k z a r A u :
 let d:=profile k z in
 z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 lock z u<=k ->
 forall j,j<=u/2 -> (dlo d<=valueAt d r u j<=dM d)%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u j)) /\
 (j=u/2 -> merge_test (dP d) (dD0 d) (valueAt d r u j)).
Proof.
 intros d Z0 H E L j I W. pose proof (base_room z u).
 assert (K:60<=k) by lia.
 destruct (Nat.eq_dec z 0) as [T|T].
 - subst z. rewrite (E eq_refl) in H.
   apply (lin3e645_use.one_mark adjustment initial_coeff k r a 0 u j K Z0 H I W).
   exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u L))|].
   split;[exact (fourth_wok k u j L I)|intro;exact (fourth_merge k u j L I)].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & U). subst A.
   exact (lin3e645_use.one_mark f B k r a z u j K Z0 H I W
     (lin3e646_variable.early_marker f B k z u j ltac:(unfold rowIndex;lia) I L)).
Qed.
End lin3e648_mark.

Module lin3e648_rules.
Import lin3e584_row lin3e591_orbit lin3e570_row lin3e573_land lin3e587_inside lin3e644_row lin3e592_limit lin3e592_base lin3e645_use lin3e645_close
 lin3e646_variable lin3e648_wide lin3e587_edge lin3e648_mark lin3e647_price lin3e582_route.
Local Opaque rowFund rowPrice lin3e573_order.capital.
Local Transparent rowFacts.
Theorem profile_rules k z a r A h :
 6<=k -> z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 rowRules (profile k z) r h.
Proof.
 intros K Z0 H E. destruct (profiles k z K Z0) as (D & R & C).
 pose proof (proj1 H) as V.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V)))))) as Pos.
 split;[exact D|]. split;[exact Pos|]. split.
 - intros u U.
   assert (B:lin3e587_edge.inRange (profile k z) r u) by (split;[exact (proj2 (proj2 V))|exact U]).
   apply (fund_inside _ _ u u D R Pos B (le_n u)).
   destruct (le_dec (lock z u) k) as [L|L].
   + pose proof (fun j (J:j<=u/2)=>early_marks k z a r A u Z0 H E L j J
      (mark_in_range _ _ _ u j D Pos B (le_n u) J)) as All.
     split;[intros j J;exact (proj1 (All j J))|exact (proj2 (All _ (le_n _)) eq_refl)].
   + exact (aligned_inside _ _ _ _ D eq_refl R Pos B (le_n u) (late_scan k z r a u K Z0 V ltac:(lia))).
 - split.
   + intros j F. split;[exact F|]. set (u:=h+4*j) in *.
     assert (G:forall v,S u<=v<=u+3 -> rowFund (profile k z) r v) by
       (intros v Y;exact (F v ltac:(lia))).
     apply (accepted_route _ _ _ (row_hit _ _ u R Pos G)).
     destruct (le_dec (lock z u) k) as [L|L].
     * destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & B & T). subst A.
       pose proof (base_room z u).
       exact (lin3e645_use.one_child f B k r a z u ltac:(lia) Z0 H G
           (lin3e646_variable.early_child f B k z u L)).
     * exact (late_gate k z r a u K Z0 V ltac:(lia) G).
   + intros u _ j J B. destruct (le_dec (lock z u) k) as [L|L].
     * exact (proj1 (early_marks k z a r A u Z0 H E L j J B)).
     * destruct D as (_ & _ & _ & _ & Land & _).
       exact (Land _ (late_scan k z r a u K Z0 V ltac:(lia) j J) B).
Qed.
End lin3e648_rules.

Module lin3e658_correct.
Import lin3e41_tow lin3e573_order lin3e584_row lin3e9_inv lin3e9_unit lin3e15_cross lin3e15_ucls lin3e591_land lin3e644_row lin3e644_coeff
 lin3e645_use lin3e645_formula lin3e579_res lin3e40_x lin3e40_reg lin3e316_wide lin3e38_sz.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital lin3e39_inst.lamT lin3e39_inst.kapT lin3e38_lvl.PL AP mZ.
Lemma broad_range P cl r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=AP P ->
 RangeZG cl P r.
Proof.
 intros R [C U] [L B]. destruct (wide_bounds P R) as (_ & T & _).
 pose proof (uOK_ub _ (proj1 C)). split;[exact L|].
 unfold RloG in L. lia.
Qed.
Lemma broad_correction P cl h X r :
 RegSz P -> ClsD cl -> Z.of_N (RloG cl P)<=r<=AP P ->
 r mod 4=3 -> r mod mZ h=(AP P+3-X) mod mZ h ->
 WokG X cl P h 3=true -> LandG cl P (Z.to_N r).
Proof.
 intros R C B D E W. apply (WokG_land cl P h (r mod mZ h)).
 - destruct (residue_diff _ _ _ (mZ_pos h) E) as [q Q].
   unfold WokG in *. rewrite mod_mZ_4,D. change (3 mod 4) with 3 in W.
   replace (AP P+uD cl-(r mod mZ h-3)) with
     (X+uD cl-(3-3)+(r/mZ h-q)*mZ h).
   + rewrite Z_mod_plus_full. exact W.
   + pose proof (Z.div_mod r (mZ h) ltac:(pose proof (mZ_pos h);lia)).
     rewrite Z.mul_sub_distr_r,(Z.mul_comm (r/mZ h)). (clear - E H Q; lia).
 - rewrite Z2N.id by lia. reflexivity.
 - rewrite Z2N.id by (clear - B D E; lia). exact (broad_range P cl r R C B).
Qed.
Local Open Scope nat_scope.
Local Opaque WokG.
Lemma broad_mark f k z r a u j :
 let d:=profile k z in let v:=valueAt d r u j in
 (forall i,coeff i (f i)) -> 60<=k -> z<=k -> rowFacts k z r a (f z) ->
 j<=u/2 -> (dlo d<=v<=AP (dP d))%Z -> markCert f k z u j ->
 LandG (dcl d) (dP d) (Z.to_N v).
Proof.
 intros d v B K Z0 H J V (h & [U W] & L & _).
 assert (I:j<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (lin3e645_formula.plain_marker f B k r a z u j h K H U W Z0 I) as E.
 exact (broad_correction (dP d) (rowClass z) h _ v (proj1 (proj2 (profile_ok k z K Z0)))
   (profile_class z) V (row_mod4 k z r u j K Z0 (proj1 (proj2 (proj1 H))) I) E L).
Qed.
End lin3e658_correct.

Module lin3e658_profile.
Import lin3e584_row lin3e591_orbit lin3e644_row lin3e592_limit lin3e592_base lin3e645_close lin3e646_variable lin3e593_mark lin3e593_merge
 lin3e592_room lin3e648_wide lin3e648_mark lin3e316_wide lin3e658_general lin3e658_correct.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice lin3e573_order.capital lin3e39_inst.lamT lin3e39_inst.kapT lin3e38_lvl.PL lin3e9_unit.AP
 lin3e15_cross.WokG lin3e9_inv.mZ lin3e573_order.valueAt.
Theorem extend_profile k z r a A u :
 6<=k -> z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 extendible (profile k z) r u.
Proof.
 intros K Z0 H E. destruct (broad_profile k z K Z0) as (C & V & W).
 split;[exact C|]. split;[exact V|].
 intros j I B.
 destruct (le_dec (lock z u) k) as [L|L].
 2:{ pose proof (proj1 (profiles k z K Z0)) as D.
     exact (proj1 (proj2 (wide_properties _ D W)) _
       (late_scan k z r a u K Z0 (proj1 H) ltac:(lia) j I) B). }
 pose proof (base_room z u). assert (M:60<=k) by lia.
 destruct (Nat.eq_dec z 0) as [T|T].
 - subst z. rewrite (E eq_refl) in H.
   apply (broad_mark adjustment k 0 r a u j initial_coeff M Z0 H I B).
   exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u L))|].
   split;[exact (fourth_wok k u j L I)|intro;exact (fourth_merge k u j L I)].
 - destruct (with_coeff _ _ (proj1 (proj2 H))) as (f & F & U). subst A.
   exact (broad_mark f k z r a u j F M Z0 H I B
     (lin3e646_variable.early_marker f F k z u j ltac:(unfold rowIndex;lia) I L)).
Qed.
End lin3e658_profile.

Module lin3e665_all.
Import List lin3e584_row lin3e644_row lin3e658_profile lin3e591_orbit lin3e665_align.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall
 lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand
 lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e437_six.secondD lin3e642_pay.visits_left lin3e565_tail.thirdLength
 lin3e570_row.rowPrice lin3e570_row.rowFund lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present profile.
Theorem later_profile k z r a A u :
 6<=k -> z<=k -> rowFacts k z r a A -> (z=0 -> A=adjustment z) ->
 durable (profile k z) r u.
Proof.
 intros K Z0 H E v i U I X.
 exact (proj2 (proj2 (extend_profile k z _ _ _ v K Z0 H E)) i
  (Nat.le_trans _ _ _ I (Nat.div_le_mono _ _ 2 ltac:(lia) U)) X).
Qed.
Local Transparent lin3e642_pay.visits_left.
End lin3e665_all.
