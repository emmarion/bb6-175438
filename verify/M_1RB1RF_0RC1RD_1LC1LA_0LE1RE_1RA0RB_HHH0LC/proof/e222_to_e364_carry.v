(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate e12_to_e17_bval e17_to_f74_low
 e197_to_e213_contact e213_to_e220_choice e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e33_to_e115_p10 e33_to_e36_yz
 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor m1_to_m2_reent.
From L3 Require lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e222_guard.
Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv
 lin3e220_merge lin3e220_choice lin3e115_p10 lin3e26_step lin3e28_cert lin3e38_l1c lin3e35_hcr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childTest ka i j w :=
 AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)+PE8K ka.
Definition childOK ka i j w :=
 let Y:=childTest ka i j w in
 0<=Y /\ 2*Y<=m5K ka /\
 winC (2*S (PK ka)+2) (ka+4) (ka+4) 0 (Z.to_N Y mod 4^N.of_nat (S (ka+4)))=true.
Definition childWidth ka := (2*PK ka+3)%nat.
Lemma width_eq ka :
 sizeM ka=S (childWidth ka) /\ sizeM ka=(2*S (PK ka)+2)%nat.
Proof. unfold sizeM,PEof,childWidth. lia. Qed.
Lemma child_short ka i j w : (3<=ka)%nat ->
 signedM ka i j w=childTest ka i j w+6*Z.of_nat (PK ka)+12.
Proof.
 intro K. unfold signedM,billM,childTest,lin3e212_merge.debit.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)),(psiE0_K ka K). lia.
Qed.
Definition cycleGap ka i j :=
 (AvK ka+1)*remT ka (i+2) (S j)+OGK ka-4-KKv ka+
   4*remT ka (i+4) (S j)-UKKv ka.
End lin3e222_guard.

Module lin3e222_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e213_train lin3e35_kap
 lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e13_turn lin3e9_inv lin3e220_merge lin3m2_ahalf lin3e28_carry lin3e28_cert
 lin3e38_l1c lin3e38_cyc lin3e36_deb lin3m3_child lin3e19_cert lin3e27_law lin3e36_cyc lin3e222_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition psiIn ka i j := AvK ka*remT ka i j+PEK ka.
Lemma input_value ka i j rho m :
 paidM ka i j rho m -> psi (evenF (sizeM ka)) rho=psiIn ka i j.
Proof.
 intros (J & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Theorem build_child ka i j w rho m :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> childOK ka i j w ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H (A & B & V) P. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ (ka+4) (ka+4) 0 (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - exact A.
 - rewrite Y. exact B.
 - rewrite Y. exact V.
Qed.
Definition above ka := (2*childWidth ka+3)%nat.
Definition afterChild ka g := Z.to_nat (Z.of_nat g-ccUK ka).
Definition ascent ka l Xs s n g r :=
 cfgR (ls l (btoks Xs)) (N.to_nat n) (enc (phiON (above ka) s))
   (tc t1 *> [S0]^^(afterChild ka g) *> r).
Lemma gap_child ka z g :
 (3<=ka)%nat -> (S (sizeM ka)<=z)%nat -> p4 z<=Z.of_nat g ->
 ccUK ka<=Z.of_nat g /\ Z.of_nat (afterChild ka g)=Z.of_nat g-ccUK ka /\
 p4 (sizeM ka)<=Z.of_nat (afterChild ka g).
Proof.
 intros K Q G. pose proof (compare_p4 _ _ Q) as E. rewrite fourS in E.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L. rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (ccU_K ka K) as H. fold (childWidth ka) in H.
 pose proof (four_pos (sizeM ka)).
 unfold afterChild. fold (childWidth ka). lia.
Qed.
Lemma climb_child ka rho m w g l Xs r ct s inc :
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 ccUK ka<=Z.of_nat g ->
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s (inc+m)%N g r.
Proof.
 intros P C H.
 pose proof (hu16_K ka) as U.
 assert (B:Z.of_nat (debc P)+U16' (PK ka)<=Z.of_nat g) by exact H.
 assert (Y:Z.of_nat (afterChild ka g)=Z.of_nat g-Z.of_nat (debc P)-U16' (PK ka))
    by (unfold afterChild;fold (childWidth ka);fold P;lia).
 pose proof (childChk_run P rho _ ct _ s 4 inc _ l (btoks Xs) (N.to_nat m)
   (g-debc P) (afterChild ka g) r C
   ltac:(unfold U16' in B,U;fold (childWidth ka) in B,U;fold P in B,U;lia)
   ltac:(unfold U16' in B,U,Y;fold (childWidth ka) in B,U,Y;fold P in B,U,Y;lia)) as R.
 replace (debc P+(g-debc P))%nat with g in R by lia.
 rewrite Nat2N.id in R.
 unfold mergedM,scene,evenF,ascent,above.
 rewrite (proj1 (width_eq ka)),WOv_D7,N2Nat.inj_add. exact R.
Qed.
End lin3e222_child.

Module lin3e222_values.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e213_contact lin3e35_kap lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice
 lin3e38_cyc lin3m3_child lin3e19_cert lin3e16_child lin3e20_carry lin3e27_law lin3e222_guard lin3e222_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childPsi15 ka i j w :=
 CD (PK ka)-30*FF (childWidth ka)*(psiIn ka i j-(Z.of_nat w-4)).
Definition childMass3 ka i j w :=
 3*(gainM ka i j-3-psiIn ka i j+(Z.of_nat w-4))+
 2*FF (childWidth ka)+12*Z.of_nat (childWidth ka)+55.
Definition childNumbers ka i j w s n :=
 let F:=FO (above ka) tE in
 (s<=2*LpN (above ka))%N /\
 15*psi F s=childPsi15 ka i j w /\
 3*(Z.of_N n+Z.of_nat (cellsFN F s))=childMass3 ka i j w.
Lemma child_values ka i j w rho m ct s inc :
 (4100<=w)%nat -> paidM ka i j rho m ->
 let P:=childWidth ka in
 childChk P rho (N.of_nat (w-4)) ct=Some ((2*P+3)%nat,s,4%nat,inc,debc P) ->
 (s<=2*LpN (above ka))%N ->
 childNumbers ka i j w s (inc+m).
Proof.
 intros W M P C Y.
 pose proof (input_value _ _ _ _ _ M) as U.
 unfold evenF in U. rewrite (proj1 (width_eq ka)) in U. fold P in U.
 destruct M as (_ & _ & G & _).
 destruct (e20_carry_value P rho _ ct (above ka) s 4 inc _ C Y) as (X & L).
 rewrite U in X.
 assert (E:Z.of_N (N.of_nat (w-4))=Z.of_nat w-4) by lia.
 rewrite E in X,L.
 split;[exact Y|]. split.
 - unfold childPsi15,CD. fold (childWidth ka). fold P.
   change (Z.of_nat 4) with 4 in X. rewrite X. ring.
 - rewrite cellsFN_O. rewrite psiE_cells in U.
   unfold childMass3. fold P.
   change (Z.of_nat 4) with 4 in L. lia.
Qed.
Theorem frozen_carry ka i j w rho m g l Xs r :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m ->
 childOK ka i j w -> ccUK ka<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n, childNumbers ka i j w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G.
 destruct (build_child _ _ _ _ _ _ K W M A) as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ K);destruct A as (H & _);lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
End lin3e222_values.

Module lin3e703_bound.
Import lin3e35_kap lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e115_p10 lin3e26_step lin3e35_hcr lin3e36_yz lin3e32_scal
 lin3e222_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem expanded_fifth ka (Hk:(3<=ka)%nat) u : 0 <= u -> D0K ka + 4 * reOf (crK ka) (reOf (crK ka) (256 * u + crK ka)) <= 20*m4K ka -> 2 * YzFK ka u <= m5K ka.
Proof.
  intros Hu Hb. pose proof (hcr0_K ka Hk) as Hc. pose proof (Av_pos (PK ka)) as HA.
  pose proof (YzF_upper (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (PE8K ka) u ltac:(lia) Hc Hu) as HU.
  pose proof (Br_le ka Hk) as HB.
  set (t := reOf (crK ka) (reOf (crK ka) (256 * u + crK ka))) in *.
  assert (Ht0 : 0 <= t) by (unfold t; rewrite !reOf_val; lia).
  assert (E5 : 4 ^ Z.of_nat (2 * S (PK ka) + 2) = 256 * (4 ^ Z.of_nat (PK ka) * 4 ^ Z.of_nat (PK ka))).
  { replace (Z.of_nat (2 * S (PK ka) + 2)) with (4 + (Z.of_nat (PK ka) + Z.of_nat (PK ka))) by lia.
    rewrite !Z.pow_add_r by lia. reflexivity. }
  rewrite E5. set (a := 4 ^ Z.of_nat (PK ka)) in *.
  assert (Ha : 1 <= a) by (unfold a; pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)); lia).
  assert (H4 : 4 * t + 1 <= 20*a) by lia.
  assert (Hat : a * (4 * t + 1) <= a * (20*a)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (a * (4*t+1)) with (a*(4*t)+a) in Hat by ring. replace (a*(20*a)) with (20*(a*a)) in Hat by ring.
  replace (128 * a * t) with (32 * (a * (4 * t))) in HU by ring. lia.
Qed.
Theorem extended_test ka i j w :
 (3<=ka)%nat -> (2<=j)%nat ->
 valOKh ka i j -> capK ka<=tokJ ka i j ->
 D0K ka + 4*remT ka (i+6) (S (S j))<=20*m4K ka ->
 Z.of_nat w=cycleGap ka i j ->
 childOK ka (i+6) (S (S j)) w.
Proof.
 intros K J V C H W. unfold cycleGap in W.
 assert (E:expOK i j) by (unfold expOK,valOKh in *;lia).
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by lia.
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 rewrite L,B in H.
 unfold childOK. cbv zeta. rewrite Y.
 pose proof (Yz0_K ka K x T) as N0.
 split;[exact N0|]. split;[exact (expanded_fifth ka K x T H)|].
 rewrite <-Y. unfold childTest. rewrite W,L.
 apply (yz1_win ka K).
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - apply (remT_resH ka K);[lia|unfold valOKh in *;lia].
 - rewrite <-Y in N0. unfold childTest in N0. rewrite W,L in N0. exact N0.
Qed.
End lin3e703_bound.

Module lin3e492_prices.
Import lin3e83_law lin3e92_crossz lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e137_cnt.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma linear_price ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> (i<=12*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E.
 assert (K0:(3<=ka)%nat) by lia.
 assert (T:2*Z.of_nat ka+25+10*Z.of_nat (j-2)<=xiZ ka i j).
 { unfold xiZ. pose proof (pK_big ka ltac:(lia)). unfold expZ in E. lia. }
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite !Z.pow_add_r,!Z.pow_mul_r in L by lia.
 change ((2^2)^Z.of_nat ka) with (uK ka) in L.
 change (2^25) with 33554432 in L.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { eapply Z.lt_le_trans;[|exact L].
   eapply Z.lt_le_trans with (m:=uK ka*33554432*1021^Z.of_nat (j-2)).
   - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|lia].
   - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 split.
 - apply (proj2 (cross_Y ka K0 i j J E)).
   pose proof (proj2 (band_small ka K0 i j E) A).
   pose proof (Yq_pos ka K0 i j J E). lia.
 - unfold bandR. apply Z.leb_le. apply (proj1 (bandT_rem ka K0 i j J E)).
   apply (proj2 (bandT_small ka K0 i j J E)).
   unfold bB. apply Z.ltb_lt. exact A.
Qed.
End lin3e492_prices.

Module lin3e492_band.
Import lin3e35_hcr lin3e92_inv lin3e115_entry lin3e222_guard lin3e37_lean lin3e492_prices lin3e26_step lin3e94_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cycle_bounds ka i j w :
 (6<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in 0<=y /\ 2*y<=m5K ka.
Proof.
 intros K0 J E I W.
 assert (K:(3<=ka)%nat) by lia.
 pose proof (proj1 (linear_price ka i j K0 J ltac:(lia) E)) as C.
 pose proof (proj2 (linear_price ka (i+6) (S (S j)) K0 ltac:(lia) I
    ltac:(unfold lin3e134_tok.expZ;unfold expOK in E;lia))) as H.
 unfold cycleGap in W.
 destruct (remT_range ka K i j J E C) as (U & _).
 set (x:=remT ka i j) in *.
 assert (T:0<=x) by lia.
 set (cr:=crK ka).
 assert (A:remT ka (i+2) (S j)=reOf cr x) by (symmetry;apply (remT_re ka K i j J E)).
 assert (B:remT ka (i+4) (S j)=reOf cr (256*x+cr)).
 { replace (i+4)%nat with (i+2+2)%nat by lia. unfold cr,x.
   rewrite (remT_f ka K i j J E). symmetry. apply (remT_re ka K);[exact J|unfold expOK in *;lia]. }
 assert (L:remT ka (i+6) (S (S j))=reOf cr (remT ka (i+4) (S j))).
 { replace (i+6)%nat with (i+4+2)%nat by lia.
   symmetry. apply (remT_re ka K);[lia|unfold expOK in *;lia]. }
 assert (Y:childTest ka (i+6) (S (S j)) w=YzFK ka x).
 { unfold childTest. rewrite W,L,B,A. reflexivity. }
 unfold bandR in H. apply Z.leb_le in H. rewrite L,B in H.
 cbv zeta. rewrite Y. split.
 - exact (Yz0_K ka K x T).
 - exact (Yz5_K ka K x T H).
Qed.
End lin3e492_band.

Module lin3e364_carry.
Import Individual62 lin3e35_kap lin3b1_jump lin3e213_contact lin3e220_merge lin3e222_guard lin3e28_cert lin3e222_child lin3e19_cert lin3e28_carry
 lin3e36_deb lin3m3_child lin3e213_pair lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem window_child ka i j w rho m k0 u k :
 (3<=ka)%nat -> (4100<=w)%nat -> paidM ka i j rho m -> let y:=childTest ka i j w in
 0<y -> 2*y<=5*p4 (sizeM ka) ->
 winC (2*S (PK ka)+2) k0 u k (Z.to_N y mod 4^N.of_nat (S u))=true ->
 let P:=childWidth ka in
 exists ct s inc,
 childChk P rho (N.of_nat (w-4)) ct = Some ((2*P+3)%nat,s,4%nat,inc,debc P) /\
 (s<=2*LpN (2*P+3))%N.
Proof.
 intros K W H y A B V P. unfold y in *. pose proof (input_value _ _ _ _ _ H) as U.
 destruct H as (I & _). destruct (width_eq ka) as (X & Y).
 apply (certC_dec _ _ _ k0 u k (debB_cK ka K)).
 apply (certC_intro _ (sizeM ka) _ _ (childTest ka i j w)).
 - exact X.
 - unfold PK. lia.
 - exact I.
 - lia.
 - unfold evenF in U. rewrite U,Y. unfold childTest,psiIn. lia.
 - lia.
 - rewrite <-p4_eq. exact B.
 - rewrite Y. exact V.
Qed.
End lin3e364_carry.
