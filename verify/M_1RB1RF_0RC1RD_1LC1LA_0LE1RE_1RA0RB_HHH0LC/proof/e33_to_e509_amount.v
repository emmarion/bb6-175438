(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e16_lives lin3e94_reg.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e137_to_e293_walk e15_to_e17_bval e210_to_e690_price
 e26_to_e34_link e27_to_e38_up e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary
 e9_to_e16_pi r_to_t_count.
From L3 Require lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e222_guard.
Import lin3e35_kap lin3e20_zone lin3e213_pair lin3e37_lean lin3e92_inv lin3e220_merge lin3e220_choice lin3e38_l1c.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childTest ka i j w :=
 AvK ka*remT ka i j+PEK ka-(Z.of_nat w-4)+PE8K ka.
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
Import lin3e16_child lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e35_kap
 lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_inv lin3e220_merge lin3m2_ahalf lin3e38_l1c lin3e38_cyc
 lin3e27_law lin3e222_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition psiIn ka i j := AvK ka*remT ka i j+PEK ka.
Lemma input_value ka i j rho m c :
 paidM ka i j rho m c -> psi (evenF (sizeM ka)) rho+Z.of_N c=psiIn ka i j+4.
Proof.
 intros (J & _ & D & _).
 assert (A:(rho<=maxSN (evenF (sizeM ka)))%N)
    by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 pose proof (used_psi (evenF (sizeM ka)) rho rho (or_introl eq_refl) A (N.le_refl _)) as P.
 rewrite N.sub_diag in P. unfold demand,billM,lin3e212_merge.debit,psiIn,evenF,sizeM in *. lia.
Qed.
Theorem build_child ka i j w rho m c :
 (3<=ka)%nat -> (N.to_nat c<=w)%nat -> paidM ka i j rho m c ->
 let Y:=childTest ka i j w in
 3<=Y -> 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) ->
 let P:=childWidth ka in
 exists s inc e, Child P rho (N.of_nat (w-N.to_nat c)) s inc e.
Proof.
 intros K W H y A B P. unfold y in *. pose proof (input_value _ _ _ _ _ _ H) as U.
 destruct H as (I & _). pose proof (width_eq ka) as (X & Y).
 assert (SP:(S P=2*S (PK ka)+2)%nat) by (rewrite <-Y,X;reflexivity).
 assert (V:psi (FE (S P) tE) rho-Z.of_N (N.of_nat (w-N.to_nat c))+4*Z.of_nat (S P)+8=childTest ka i j w).
 { unfold evenF in U. rewrite Y in U. rewrite SP. unfold childTest,psiIn in *. lia. }
 apply (lin3e16_lives.child_lives P rho);cbv zeta.
 - pose proof (lin3e37_winc.P_ka ka K). unfold P,childWidth. lia.
 - rewrite SP,<-Y. lia.
 - rewrite V. right. exact A.
 - rewrite V,SP. exact B.
Qed.
Definition above ka := (2*childWidth ka+3)%nat.
(* The gap behind the child: the overflow leaves g+4 blanks, the climb takes its fee and the child settles in e. *)
Definition afterChild ka g e := Z.to_nat (Z.of_nat g+4-ccUK ka-Z.of_N e).
Definition ascent ka l Xs s n g e r :=
 cfgR (ls l (btoks Xs)) (N.to_nat n) (enc (phiON (above ka) s))
   (tc t1 *> [S0]^^(afterChild ka g e) *> r).
Lemma gap_child ka z g :
 (3<=ka)%nat -> (S (sizeM ka)<=z)%nat -> p4 z<=Z.of_nat g ->
 ccUK ka+4*Z.of_nat (above ka)+4<=Z.of_nat g /\
 forall e, Z.of_N e<=4*Z.of_nat (above ka)+4 ->
 Z.of_nat (afterChild ka g e)=Z.of_nat g+4-ccUK ka-Z.of_N e /\ p4 (sizeM ka)<=Z.of_nat (afterChild ka g e).
Proof.
 intros K Q G. pose proof (compare_p4 _ _ Q) as E. rewrite fourS in E.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L. rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (ccU_K ka K) as H. fold (childWidth ka) in H.
 pose proof (lin3e38_lvk.p4_lin (sizeM ka) ltac:(unfold sizeM,lin3e20_zone.PEof,PK;lia)) as M. rewrite <-p4_eq in M.
 assert (A:Z.of_nat (above ka)=2*Z.of_nat (sizeM ka)+1) by (pose proof (proj1 (width_eq ka));unfold above;lia).
 rewrite A. assert (1<=Z.of_nat (sizeM ka)) by (unfold sizeM,lin3e20_zone.PEof;lia). fold (childWidth ka). split;[lia|]. intros e B. unfold afterChild. fold (childWidth ka). lia.
Qed.
Lemma climb_child ka rho m c w g l Xs r s inc e :
 let P:=childWidth ka in
 Child P rho (N.of_nat (w-N.to_nat c)) s inc e ->
 ccUK ka+Z.of_N e<=Z.of_nat g ->
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m c -[tm]->+
 ascent ka l Xs s (inc+m)%N g e r.
Proof.
 intros P (_ & _ & Run & _) H.
 unfold mergedM,scene,evenF,ascent,above. cbn [phiFN fst snd].
 rewrite (proj1 (width_eq ka)),N2Nat.inj_add,<-(Nat2N.id (w-N.to_nat c)). apply Run.
 pose proof (U16_nonneg P) as U0. unfold afterChild,U16',P,childWidth in *. lia.
Qed.
End lin3e222_child.

Module lin3e222_values.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e213_contact lin3e35_kap lin3e213_pair lin3e220_merge lin3m2_ahalf lin3e220_choice
 lin3e38_cyc lin3e16_child lin3e27_law lin3e222_guard lin3e222_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition childPsi15 ka i j w :=
 CD (PK ka)-30*FF (childWidth ka)*(psiIn ka i j-(Z.of_nat w-4)).
Definition childMass3 ka i j w :=
 3*(gainM ka i j-3-psiIn ka i j+(Z.of_nat w-4))+
 2*FF (childWidth ka)+12*Z.of_nat (childWidth ka)+55.
(* The token does not see the e blanks in which the child has settled; its value has fallen by e. *)
Definition childNumbers ka i j w s n e :=
 let F:=FO (above ka) tE in
 (s<=2*LpN (above ka))%N /\ Z.of_N e<=4*Z.of_nat (above ka)+4 /\
 15*(psi F s+Z.of_N e)=childPsi15 ka i j w+60 /\
 3*(Z.of_N n+Z.of_nat (cellsFN F s))+12=childMass3 ka i j w+3*Z.of_N e.
Lemma child_values ka i j w rho m c s inc e :
 (N.to_nat c<=w)%nat -> paidM ka i j rho m c ->
 let P:=childWidth ka in
 Child P rho (N.of_nat (w-N.to_nat c)) s inc e ->
 childNumbers ka i j w s (inc+m) e.
Proof.
 intros W M P (Y & E0 & _ & X & L).
 pose proof (input_value _ _ _ _ _ _ M) as U.
 unfold evenF in U. rewrite (proj1 (width_eq ka)) in U. fold P in U.
 destruct M as (_ & _ & _ & G).
 replace (2*P+3)%nat with (above ka) in Y,E0,X,L by (unfold above,P,childWidth;lia).
 assert (E:Z.of_N (N.of_nat (w-N.to_nat c))=Z.of_nat w-Z.of_N c) by lia.
 rewrite E in X,L.
 split;[exact Y|]. split;[exact E0|]. split.
 - unfold childPsi15,CD. fold (childWidth ka). fold P.
   rewrite X. replace (psi (FE (S P) tE) rho) with (psiIn ka i j+4-Z.of_N c) by lia. ring.
 - rewrite cellsFN_O. rewrite psiE_cells in U.
   unfold childMass3. fold P. lia.
Qed.
Theorem carry_checked ka i j w rho m c g l Xs r :
 (3<=ka)%nat -> (N.to_nat c<=w)%nat -> paidM ka i j rho m c ->
 let Y:=childTest ka i j w in
 3<=Y -> 15*Y<44*4^Z.of_nat (2*S (PK ka)+2) -> ccUK ka+4*Z.of_nat (above ka)+4<=Z.of_nat g ->
 (0<signedM ka i j w) /\
 exists s n e, childNumbers ka i j w s n e /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m c -[tm]->+
 ascent ka l Xs s n g e r.
Proof.
 intros K W M y A B G.
 destruct (build_child _ _ _ _ _ _ _ K W M A B) as (s & inc & e & C).
 split;[rewrite (child_short _ _ _ _ K);unfold y in A;lia|].
 exists s,(inc+m)%N,e. pose proof (child_values _ _ _ _ _ _ _ _ _ _ W M C) as N. split;[exact N|].
 exact (climb_child ka rho m c w g l Xs r s inc e C ltac:(pose proof (proj1 (proj2 N));lia)).
Qed.
End lin3e222_values.

Module lin3e492_rem.
(* Either orientation of the low window follows from the same price. *)
Import lin3e9_unit lin3e35_kap lin3e35_hcr lin3e35_cst lin3e83_law lin3e92_inv lin3e93_sweep lin3e482_price.
Local Open Scope Z_scope.
Lemma low_charge k i j w : (3<=k)%nat -> (2*w<=P0K k)%nat ->
  expOK i j ->
  exists q, 15*(3*Z.of_nat (PK k)+4+remT k i j) =
    -(Yq k i j + 320*p4 k + 73) + p4 w*q.
Proof.
  intros K W E. rewrite (p4_eq k).
  apply (lin3e134_tok.Price.digits k i j _ K E).
  destruct (factor2 w (pK k) ltac:(unfold pK;lia)) as (q & H).
  exists q. rewrite <- p2_pow,H. ring.
Qed.


Lemma landing_digits k i j w : (3<=k)%nat -> (2*w<=P0K k)%nat ->
  expOK i j ->
  exists z, 15*(AP (PK k)+1-remT k i j) = Yq k i j+320*p4 k-32+p4 w*z.
Proof.
  intros K W E. destruct (low_charge k i j w K W E) as (q & D).
  assert (B : (4^Z.of_nat w | 4^Z.of_nat (S (PK k))))
    by (apply lin3e35_wok.pow_divide; unfold PK; lia).
  destruct B as [b B]. rewrite <- (p4_eq w) in B.
  pose proof (pow4_L (PK k)) as A. rewrite B in A.
  rewrite AP_K by exact K. exists (30*b-q). ring_simplify. lia.
Qed.
(* The token is 11 modulo 12 and the register width is a multiple
   of four, fixing the last digit independently of the window. *)
Lemma rem_four ka i j : (3<=ka)%nat -> expOK i j ->
 remT ka i j mod 4=1.
Proof.
 intros K E. pose proof (tok_div3 ka K i j E) as T. rewrite KR_K in T by exact K.
 pose proof (lin3e105_model.tokJ_m12 ka i j ltac:(unfold expOK in E;lia)).
 pose proof (lin3e35_wok.P_four ka K). lia.
Qed.
End lin3e492_rem.

Module lin3e703_bound.
Import lin3e35_kap lin3e94_reg lin3e37_lean lin3e92_inv lin3e35_hcr lin3e222_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Import lin3e32_scal lin3e37_winc lin3e492_rem.
(* Count from the first paid pair, at (i+2,j+1). This includes the
   opening, whose preceding pair has no level-two price. *)
Lemma cycle_identity ka i j w : (3<=ka)%nat ->
 let r:=remT ka (i+2) (S j) in let s:=remT ka (i+4) (S j) in
 let t:=remT ka (i+6) (S (S j)) in
 childTest ka (i+6) (S (S j)) w+Z.of_nat w =
 cycleGap ka i j + (128*m4K ka*(t-r)+32*m4K ka-15*Z.of_nat (PK ka)-r-26-4*s).
Proof.
 intros K r s t. pose proof (Br_K ka K).
 unfold childTest,cycleGap. fold r s t. ring_simplify. lia.
Qed.
(* The same bound applies at every crossing ratio. *)
Lemma test_limits ka i j w a b :
 (3<=ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) ->
 Z.of_nat w=cycleGap ka i j ->
 0<a -> a*(D0K ka+4*remT ka (i+6) (S (S j)))<=b*m4K ka ->
 let y:=childTest ka (i+6) (S (S j)) w in
 100*m4K ka<=y /\ 8*a*y<b*4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros K J E W A H y.
 assert (R:0<remT ka (i+2) (S j)).
 { pose proof (lin3e221_blocks.rem_nonneg ka (i+2) (S j) K E).
   pose proof (rem_four ka (i+2) (S j) K E). lia. }
 pose proof (remT_f ka K (i+2) (S j) E) as F.
 replace (i+2+2)%nat with (i+4)%nat in F by lia.
 pose proof (remT_re ka K (i+4) (S j) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
 replace (i+4+2)%nat with (i+6)%nat in G by lia. rewrite reOf_val in G.
 pose proof (cycle_identity ka i j w K) as M. cbv zeta in M. fold y in M.
 pose proof (a_ge ka K). pose proof (hcr0_K ka K).
 set (r:=remT ka (i+2) (S j)) in *. set (s:=remT ka (i+4) (S j)) in *.
 set (t:=remT ka (i+6) (S (S j))) in *. set (x:=m4K ka) in *.
 assert (Lo:x+r+4*s<=x*(t-r)).
 { pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) (ltac:(lia):1+r+4*s<=t-r)).
   nia. }
 assert (U:8*y<256*x*(D0K ka+4*t)) by nia.
 replace (4^Z.of_nat (2*S (PK ka)+2)) with (256*(x*x)).
 - apply (Z.mul_lt_mono_pos_l a _ _ A) in U.
   pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) H). lia.
 - replace (Z.of_nat (2*S (PK ka)+2)) with (4+(Z.of_nat (PK ka)+Z.of_nat (PK ka))) by lia.
   rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
End lin3e703_bound.

Module lin3e480_prices.
Import lin3e137_cnt lin3e83_law lin3e115_entry lin3e134_tok lin3e134_pat lin3e92_inv lin3e92_crossz.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bandR_Y ka i j : (3<=ka)%nat -> expOK i j ->
  (bandR ka i j=true <-> 160*Yq ka i j<2^pK ka).
Proof.
  intros K E. unfold bandR. rewrite Z.leb_le, <-(band_Y ka K i j E).
  pose proof (Price.budget ka i j K E) as T. unfold lin3e701_range.deficit in T.
  pose proof (Price.width ka). lia.
Qed.

(* The same exponent margin pays for both crossing and merging. *)
Lemma price_bound ka i j :
 (3<=ka)%nat -> (2<=j)%nat -> 0<=expZ i j ->
 4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J E I.
 assert (T:2*Z.of_nat ka+25+10*Z.of_nat (j-2)<=xiZ ka i j) by (unfold xiZ;lia).
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite !Z.pow_add_r,!Z.pow_mul_r in L by lia.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { eapply Z.lt_le_trans;[|exact L].
   eapply Z.lt_le_trans with (m:=uK ka*33554432*1021^Z.of_nat (j-2)).
   - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|lia].
   - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 apply (proj2 (band_small ka K i j E)) in A.
 split.
 - apply (proj2 (cross_Y ka K i j E)). pose proof (Yq_pos ka K i j E). lia.
 - apply (proj2 (bandR_Y ka i j K E)). exact A.
Qed.
Lemma linear_price ka i j :
 (3<=ka)%nat -> (2<=j)%nat -> (i<=12*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E. apply price_bound; [lia|exact J|exact E|].
 pose proof (pK_big ka). unfold expZ in E. lia.
Qed.
End lin3e480_prices.

Module lin3e492_band.
Import lin3e92_inv lin3e115_entry lin3e222_guard lin3e37_lean.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Import lin3e703_bound lin3e35_kap.
(* A last merge that is full, paid or not, keeps the child inside its law. *)
Lemma wide_test ka i j w :
 (3<=ka)%nat -> (1<=j)%nat -> expOK i j -> lin3e220_merge.wide_band ka (i+6) (S (S j)) ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in
 3<=y /\ 15*y<44*4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros K J E B W. unfold lin3e220_merge.wide_band in B.
 destruct (test_limits ka i j w 15 352 K J ltac:(unfold expOK in *;lia) W ltac:(lia) ltac:(lia)) as (L & T).
 pose proof (a_ge ka K). split;lia.
Qed.
Lemma narrow_test ka i j w :
 (3<=ka)%nat -> (1<=j)%nat -> expOK i j -> bandR ka (i+6) (S (S j))=true ->
 Z.of_nat w=cycleGap ka i j ->
 let y:=childTest ka (i+6) (S (S j)) w in
 3<=y /\ 8*y<4^Z.of_nat (2*S (PK ka)+2).
Proof.
 intros K J E B W.
 unfold bandR in B. apply Z.leb_le in B.
 destruct (test_limits ka i j w 1 1 K J ltac:(unfold expOK in *;lia) W ltac:(lia) ltac:(lia)) as (L & T).
 pose proof (a_ge ka K). lia.
Qed.
End lin3e492_band.
