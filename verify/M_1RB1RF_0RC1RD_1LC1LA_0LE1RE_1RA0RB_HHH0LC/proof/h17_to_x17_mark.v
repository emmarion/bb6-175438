(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow
 e481_to_e597_fixed e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate e522_to_e596_marker e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h17_limit.
Import lin3e227_relay lin3e259_index lin3e27_geo lin3e38_k2 lin3e92_inv lin3e504_hist lin3e525_plan lin3e546_order lin3e546_gate lin3e550_scale
 lin3h14_line lin3h15_e504_hist lin3h15_e525_plan lin3h17_e546_gate.
Local Open Scope Z_scope.
Lemma due_line ka Q : @lin3h15_e504_hist.due true ka Q=balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
Lemma limit_aux (m Q:nat) (V0 V1 M:Z) :
 0<=V0 -> V0=16336*V1 ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V0)<=lam2^Z.of_nat m*M ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V1)<=lam2^Z.of_nat m*M.
Proof.
 intros P E H. subst V0.
 assert (L:1<=lam2) by (unfold lam2;lia).
 assert (U:0<=muL lam2) by (unfold muL;lia).
 pose proof (Z.pow_nonneg _ (Z.of_nat m) U) as A. pose proof (Z.pow_nonneg _ (Z.of_nat Q) (Z.le_trans 0 1 _ Z.le_0_1 L)) as B.
 revert H A B. generalize (lam2^Z.of_nat m*M). generalize (muL lam2^Z.of_nat m). generalize (lam2^Z.of_nat Q).
 clear - P. intros c b a H A B.
 replace (b*(c*(16336*V1))) with (16336*((b*c)*V1)) in H by ring.
 replace (b*(c*V1)) with ((b*c)*V1) by ring. lia.
Qed.
Lemma seed_scale ka : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)=16336*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0).
Proof.
 intro K. rewrite (due_line ka 0),lin3e525_plan.amount_at.
 replace (20+8*0)%nat with (17+3)%nat by reflexivity. replace (3+2*0)%nat with (S 2) by reflexivity.
 replace (17+8*0)%nat with 17%nat by reflexivity. replace (2+2*0)%nat with 2%nat by reflexivity.
 apply shift_mass;[lia|unfold expOK;lia].
Qed.
Theorem origin_limit ka Q :
 (4<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof.
 intros K H.
 exact (limit_aux (markerAt 2 Q) Q _ _ _ (proj2 (lin3e546_order.due_floor ka 0 K)) (seed_scale ka K) H).
Qed.
Theorem origin_five ka Q : (5<=ka)%nat -> (Q<=199)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intros K U. exact (origin_limit ka Q ltac:(lia) (lin3e550_scale.safe_five ka Q K U)). Qed.
End lin3h17_limit.

Module lin3h20_admt.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3h17_limit lin3e41_tow lin3e288_reserve lin3e42_fast lin3e255_tick lin3e525_tick
 lin3e549_four lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e534_land lin3e238_range lin3e39_inst lin3e504_age lin3e530_ledger
 lin3e257_measured lin3e39_link lin3e38_fin lin3e259_index lin3e223_place lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay
 lin3h15_e505_survive lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_band lin3h17_e546_gate
 lin3h17_e549_bounds.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Definition core0 ka u := passAt lam2 (kap2K ka) (due ka 0) (4*u+3) (2*u+1).
(* Only the second of the four payments needs an upper bound.
   The other three stay nonnegative even after the root limit. *)
Lemma pass_floor ka Q m : 4<=ka -> m<=Q ->
 (0<=passAt lam2 (kap2K ka) (due ka 0) Q m)%Z.
Proof.
 intros K M. unfold passAt. rewrite starting_at by exact K.
 change (0<=exitPay ka Q m)%Z. rewrite <-(@lin3h15_e505_pay.mark_out LINE_ ka Q m K).
 unfold lin3h15_e504_update.mark. rewrite (@lin3h15_e504_hist.written_value LINE_ ka (S Q) m K ltac:(lia)).
 pose proof (proj1 (@lin3h17_e546_order.older_floor LINE_ ka (S Q) m K)).
 pose proof (proj1 (@lin3h15_e504_band.due_band LINE_ ka 0 K ltac:(lia))) as B. unfold lo2K in B. lia.
Qed.
Theorem priced_cycle ka u R :
 4<=ka -> 4*S u+1<=R -> rootLimit ka R ->
 payable4 (lowD ka 3) (core0 ka u).
Proof.
 intros K H L.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K ka) (core0 ka u) /\
    0<=rbG lam2 (kap2K ka) (core0 ka u)<=M2K ka /\
    0<=rcG lam2 (kap2K ka) (core0 ka u) /\ 0<=rdG lam2 (kap2K ka) (core0 ka u))%Z.
 unfold core0. rewrite <-A,<-B,<-C,<-D.
 split;[apply pass_floor;lia|]. split.
 - replace (S (S (4*u+3))) with (4*S u+1) by lia.
   apply (dated_bounds ka _ R _ K H L). destruct (markers_four (S u)) as (_ & J & _). lia.
 - split;apply pass_floor;lia.
Qed.
Lemma core0_next ka u :
 core0 ka (S u)=nextCore (lowD ka 3) (core0 ka u).
Proof.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (_ & _ & _ & _ & F).
 unfold core0. replace (4*S u+3) with (S (S (S (S (4*u+3))))) by lia.
 replace (2*S u+1) with (S (S (2*u+1))) by lia. exact F.
Qed.
Theorem root_ready_cycle ka u G :
 4<=ka -> rootLimit ka (4*S (S u)+2) -> rich (upperP ka) G ->
 cycleReady (lowD ka 3) (core0 ka u) G.
Proof.
 intros K L T. split;[apply root_ok;lia|].
 split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (4*S (S u)+2) K);[lia|exact L]|].
 rewrite <-core0_next. exact (conj (priced_cycle ka (S u) (4*S (S u)+2) K ltac:(lia) L) T).
Qed.
Lemma pass_exit ka Q m : 4<=ka -> passAt lam2 (kap2K ka) (due ka 0) Q m=exitPay ka Q m.
Proof. intro K. unfold passAt. rewrite starting_at by exact K. reflexivity. Qed.
Lemma core_pays ka u : 4<=ka -> let x:=core0 ka u in let d:=2*u+2 in
 reG lam2 (kap2K ka) x=exitPay ka (2*d) d /\ rbG lam2 (kap2K ka) x=exitPay ka (2*d+1) (S d) /\
 rcG lam2 (kap2K ka) x=exitPay ka (2*d+2) (S d) /\ rdG lam2 (kap2K ka) x=exitPay ka (2*d+3) (S (S d)).
Proof.
 intros K x d.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold x,core0. rewrite <-A,<-B,<-C,<-D,!pass_exit by exact K. unfold d.
 repeat split;f_equal;lia.
Qed.
Lemma amount_row ka u G : 4<=ka -> let d:=2*u+2 in
 further (upperP ka) (exitPay ka (2*d+3) (S (S d))) (fee ka d) (far ka d G)=toRow (lowD ka 3) (core0 ka u) G.
Proof.
 intros K d. pose proof (core_pays ka u K) as H. cbv zeta in H. fold d in H. destruct H as (A & B & C & D).
 unfold toRow,trainAt. change (dP (lowD ka 3)) with (upperP ka).
 change (dlam (lowD ka 3)) with lam2. change (dkap (lowD ka 3)) with (kap2K ka).
 rewrite A,B,C,D,far_save. reflexivity.
Qed.
Lemma refund_core ka u : 4<=ka -> refund ka (2*u+2)=paidGap (lowD ka 3) (core0 ka u).
Proof.
 intros K. pose proof (core_pays ka u K) as H. cbv zeta in H. destruct H as (A & B & C & D).
 unfold paidGap,fromRow,trainAt. change (dP (lowD ka 3)) with (upperP ka).
 change (dlam (lowD ka 3)) with lam2. change (dkap (lowD ka 3)) with (kap2K ka).
 rewrite B,C,D. reflexivity.
Qed.
Definition firstAmount ka := further (upperP ka) (exitPay ka 11 6) (fee ka 4) (far ka 4 (refund ka 2)).
Local Open Scope Z_scope.
Local Opaque aged.
Lemma old_bound ka Q j :
 (4<=ka)%nat -> (j<=Q)%nat -> rootLimit ka (Nat.max Q (2*j)) -> old ka (S Q) j<=M2K ka.
Proof.
 intros K J H. set (n:=Nat.max Q (2*j)) in *.
 assert (A:fitsLast ka n (markerAt 2 n)) by exact (proj1 (limit_iff _ _ K) H).
 assert (E:(j<=markerAt 2 n<=n)%nat).
 { unfold markerAt. pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). unfold n in *. lia. }
 assert (V:old ka (S Q) j<=old ka (S n) j).
 { assert (Q<=n)%nat by (unfold n;lia). clear A E H. clearbody n. induction H0 as [|q H0 IH];[lia|].
   exact (Z.le_trans _ _ _ IH (later_index ka (S q) j K ltac:(lia))). }
 eapply Z.le_trans;[exact V|]. eapply Z.le_trans;[exact (older_index ka (S n) j (markerAt 2 n) K ltac:(lia))|exact A].
Qed.
Lemma core_form ka u : (4<=ka)%nat -> core0 ka u=aged ka (2*u+1) (due ka (2*u+2)).
Proof.
 intro K. unfold core0. rewrite pass_exit by exact K.
 rewrite (written_exit ka (4*u+3) (2*u+1) K ltac:(lia)). unfold atAge.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat by lia.
 replace (4*u+3-(2*u+2))%nat with (2*u+1)%nat by lia. reflexivity.
Qed.
Lemma old_form ka Q j d : (Q-S j=d)%nat -> old ka Q j=aged ka j (due ka d).
Proof. intros <-. reflexivity. Qed.
Lemma core_tiny_at ka u : (4<=ka)%nat -> rootLimit ka (4*u+24) -> tiny3 ka (core0 ka u).
Proof.
 intros K H.
 pose proof (kap_positive ka ltac:(lia)) as C.
 assert (U0:0<=core0 ka u) by (apply pass_floor;lia).
 assert (V:0<=vL lam2 (kap2K ka) (core0 ka u)).
 { rewrite core_form by exact K. rewrite <-(old_form ka (S (4*u+3)) (2*u+1) (2*u+2) ltac:(lia)).
   exact (proj2 (@lin3h17_e546_order.older_floor LINE_ ka (S (4*u+3)) (2*u+1) K)). }
 assert (B:aged ka (2*u+12) (due ka (2*u+2))<=M2K ka).
 { rewrite <-(old_form ka (S (4*u+14)) (2*u+12) (2*u+2) ltac:(lia)).
   apply (old_bound ka (4*u+14) (2*u+12) K ltac:(lia)).
   replace (Nat.max (4*u+14) (2*(2*u+12))) with (4*u+24)%nat by lia. exact H. }
 split;[exact U0|]. split;[exact C|].
 apply (room_tiny lam2 _ _ _ (M2K ka) eq_refl U0 C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (2*u+12) (due ka (2*u+2)))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. rewrite core_form in V|-* by exact K.
   replace (2*u+12)%nat with (11+(2*u+1))%nat by lia.
   rewrite (aged_mass ka (11+(2*u+1))),Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma core_tiny ka : (5<=ka)%nat -> rootLimit ka 24 -> tiny3 ka (core0 ka 0).
Proof. intro K. exact (core_tiny_at ka 0 ltac:(lia)). Qed.
End Line.
Local Open Scope Z_scope.
Lemma origin_digit ka : (4<=ka)%nat -> (p4 23 | 15*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Proof.
 intro K. destruct (lin3e596_digit.root_digit ka K) as [z Z0].
 rewrite (lin3h17_limit.seed_scale ka K) in Z0. revert Z0.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). intros m Z0.
 apply (Gauss (p4 23) 1021 (15*m)).
 - exists (1+2*z). change (p4 25) with (16*p4 23) in Z0. lia.
 - apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma amount_call ka : lin3h18_touch.callAmount ka 4 (@lin3h17_e512_turn.refund true ka 2)=@firstAmount true ka.
Proof.
 unfold lin3h18_touch.callAmount,firstAmount.
 replace (2*4+3)%nat with 11%nat by reflexivity. reflexivity.
Qed.
End lin3h20_admt.

Module lin3h22_values.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h15_base lin3e525_tick lin3e504_age lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq
 lin3h16_e512_turn lin3h17_e512_turn lin3h20_admt.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Definition amountAt ka u := further (upperP ka) (exitPay ka (2*(2*S u+2)+3) (S (S (2*S u+2)))) (fee ka (2*S u+2))
 (far ka (2*S u+2) (refund ka (2*u+2))).
Local Open Scope Z_scope.
Definition wt (u:nat) : Z := muL lam2^Z.of_nat (2*u+1)*lam2^Z.of_nat (2*u+2).
Lemma core_mass ka u : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (core0 ka u)=wt u*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intro K. rewrite core_form by exact K. rewrite aged_mass.
 pose proof (due_mass ka (2*u+2) 0 K) as D. replace (2*u+2+0)%nat with (2*u+2)%nat in D by lia.
 rewrite D. unfold wt. ring.
Qed.
Lemma wt_pos u : 0<wt u.
Proof. unfold wt. apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;try lia;unfold muL,lam2;lia. Qed.
Lemma wt_mono u v : (u<=v)%nat -> wt u<=wt v.
Proof.
 intro H. unfold wt. apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. unfold muL,lam2. lia.
 - apply Z.pow_le_mono_r;[unfold muL,lam2|];lia.
 - apply Z.pow_nonneg. unfold lam2. lia.
 - apply Z.pow_le_mono_r;[unfold lam2|];lia.
Qed.
End Line.
End lin3h22_values.

Module lin3h22_general.
Import lin3e8_arith Znumtheory Zpow_facts lin3e38_k2 lin3e9_unit lin3h15_base lin3e39_inst lin3e34_tr lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma last_in (l:list Z) d : l<>[] -> In (last l d) l.
Proof.
 induction l as [|x l IH];[congruence|]. intros _. destruct l as [|y l];[left;reflexivity|].
 right. exact (IH ltac:(discriminate)).
Qed.
Lemma newL_last P r rs : In (lastPaid P r rs) (newL P r rs).
Proof. unfold lastPaid. apply last_in. unfold newL. destruct (map (gOut (KR P)) rs);discriminate. Qed.
End lin3h22_general.

Module lin3h22_rises.
Import lin3e8_arith Znumtheory Zpow_facts lin3h15_base lin3e34_tr lin3e27_geo lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma newL_none P r : newL P r []=[r].
Proof. reflexivity. Qed.
Lemma newL_one P r a : newL P r [a]=[r;4*r-3*a].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal. lia. Qed.
Section Line.
Lemma wt_quad u : 4*wt u<=wt (S u).
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia.
 assert (A:0<=muL lam2^Z.of_nat (2*u+1)) by (apply Z.pow_nonneg;unfold muL,lam2;lia).
 assert (B:0<=lam2^Z.of_nat (2*u+2)) by (apply Z.pow_nonneg;unfold lam2;lia).
 revert A B. generalize (muL lam2^Z.of_nat (2*u+1)). generalize (lam2^Z.of_nat (2*u+2)). intros b a A B.
 replace (a*muL lam2^2*(b*lam2^2)) with ((muL lam2^2*lam2^2)*(a*b)) by ring.
 apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;assumption|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma mixed_range u : (S u<=3)%nat -> wt 0<=4*wt (S u)-3*wt u<=wt 4.
Proof.
 intro H. pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) 4 ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
End Line.
End lin3h22_rises.

Module lin3h24_two.
Import Znumtheory Zpow_facts lin3e27_merge lin3e38_k2 lin3t_round lin3r13_psi lin3e9_unit lin3b1_jump lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct
 lin3e39_inst lin3e257_exit lin3e34_tr lin3e27_geo lin3e525_tick lin3e525_raw lin3h22_values lin3h22_rises lin3m2_ahalf lin3e288_reserve lin3e271_full.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma wt_step u : wt (S u)=lam3*wt u.
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia. rewrite lam3_eq. unfold lamNext. ring.
Qed.
Definition ownOf P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Definition keep P (g:N) x := Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
   psi (FE (2*S P+2) tE) 0)-Z.of_nat (cOv (2*S P+2))).
Lemma save_keep P G a b : save P G a b=keep P (hold P G a) b. Proof. reflexivity. Qed.
Lemma cost_hold P b c : train_cost P b c=hold P (ownOf P b) c. Proof. reflexivity. Qed.
Lemma place_state d r rs G b t : budgeted d r rs -> readyGap d (rs,G,None,b) ->
 Rise (dP d) r (lvOf (dP d) (rs,G,None,b)::t)
   (lvOf (dP d) (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b)::t) /\
 readyGap d (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b).
Proof.
 intros B H. pose proof B as [D [U L]].
 split;[exact (RisePlace d r rs G b t B H)|].
 exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
Lemma merge_state d r rs g t : budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
 Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs)))::t) /\
 readyGap d (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs))).
Proof.
 intros B H F. pose proof B as [D [U L]].
 split;[exact (RiseMerge d r rs g t B H F)|].
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t H L F)).
Qed.
Lemma exit_two_alg l k x2 x3 x4 W : 2<=l -> vL l k x2=W -> vL l k x3=l*W -> vL l k x4=l*l*W ->
 exitR l k x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros G A2 A3 A4. unfold exitR. rewrite A4. unfold vL in A2,A3,A4.
 change (Z.of_nat 2) with 2. rewrite !Z.pow_2_r.
 replace (muL l*muL l*(l*l*W)) with (muL l*muL l*W*(l*l)) by ring.
 rewrite Z.div_mul by nia. symmetry. apply Z.div_unique_exact;[lia|]. unfold muL.
 replace ((l-1)*(4*(4*x4-3*x3)-3*(4*x3-3*x2))) with (16*((l-1)*x4)-24*((l-1)*x3)+9*((l-1)*x2)) by ring.
 assert (E4:(l-1)*x4=l*l*W-k) by (rewrite <-A4;ring).
 assert (E3:(l-1)*x3=l*W-k) by (rewrite <-A3;ring).
 assert (E2:(l-1)*x2=W-k) by (rewrite <-A2;ring).
 rewrite E4,E3,E2. ring.
Qed.
Lemma place_first d r G t : budgeted d r [] -> readyGap d ([],G,None,None) ->
 Rise (dP d) r (lvOf (dP d) ([],G,None,None)::t) (lvOf (dP d) ([r],sixGap (dP d),Some (hold (dP d) G r),None)::t) /\
 readyGap d ([r],sixGap (dP d),Some (hold (dP d) G r),None).
Proof.
 intros B H. destruct (place_state d r [] G None t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_none in R1,G1. exact (conj R1 G1).
Qed.
Local Opaque Z.of_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e27_geo.vL.
Lemma merge_second d r a g t : budgeted d r [a] -> readyGap d ([a],sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (4*r-3*a) ->
 Rise (dP d) r (lvOf (dP d) ([a],sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a)))::t) /\
 readyGap d ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a))).
Proof.
 intros B H F.
 assert (F2:merge_test (dP d) (dD0 d) (lastPaid (dP d) r [a])) by (unfold lastPaid;rewrite newL_one;exact F).
 destruct (merge_state d r [a] g t B H F2) as (R2 & G2).
 unfold lastPaid in R2,G2. rewrite newL_one in R2,G2. exact (conj R2 G2).
Qed.
Lemma place_third d r a own gf t : budgeted d r [a] -> readyGap d ([a],own,None,Some gf) ->
 Rise (dP d) r (lvOf (dP d) ([a],own,None,Some gf)::t)
   (lvOf (dP d) ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf)::t) /\
 readyGap d ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf).
Proof.
 intros B H. destruct (place_state d r [a] own (Some gf) t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_one in R1,G1. exact (conj R1 G1).
Qed.
Local Opaque exitR lam3 hold ownOf keep save train_cost.
Local Transparent Z.of_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e27_geo.vL.
End lin3h24_two.

Module lin3h30_ladder.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h15_base lin3e39_inst lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values lin3h22_rises
 lin3h24_two.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition coefAt (u k:nat) : Z := muL lam3^Z.of_nat k*wt (u-k).
Lemma lam3_four : 4<=lam3.
Proof. pose proof (wt_quad 0) as Q. rewrite (wt_step 0) in Q. pose proof (wt_pos 0). nia. Qed.
Lemma coef_zero u : coefAt u 0=wt u.
Proof. unfold coefAt. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma coef_next u k : (k<=u)%nat -> coefAt (S u) (S k)=4*coefAt (S u) k-3*coefAt u k.
Proof.
 intros H. unfold coefAt. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite wt_step,Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma wt_add a b : wt (a+b)=lam3^Z.of_nat b*wt a.
Proof.
 induction b as [|b IH].
 - replace (a+0)%nat with a by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
 - replace (a+S b)%nat with (S (a+b)) by lia. rewrite wt_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Section Line.
Context {LINE_ : Line}.
Definition massAt ka (c v:Z) : Prop := vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)).
Local Opaque lam3 wt kap3K kap2K due factor coefAt.
Fixpoint ladder ka (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massAt ka (coefAt u k) v /\ ladder ka u (S k) t
 end.
End Line.
End lin3h30_ladder.

Module lin3h32_line.
Import Znumtheory Zpow_facts lin3e41_tow lin3e34_tr lin3e27_geo lin3e525_tick lin3e15_ucls lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition cfL (l:Z) (u k:nat) : Z := muL l^Z.of_nat k*l^Z.of_nat (u-k).
Lemma cf_zero l u : cfL l u 0=l^Z.of_nat u.
Proof. unfold cfL. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma cf_next l u k : (k<=u)%nat -> cfL l (S u) (S k)=4*cfL l (S u) k-3*cfL l u k.
Proof.
 intros H. unfold cfL. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma cf_pos l u k : 4<=l -> 1<=cfL l u k.
Proof.
 intro L. unfold cfL.
 assert (0<muL l^Z.of_nat k) by (apply Z.pow_pos_nonneg;unfold muL;lia).
 assert (0<l^Z.of_nat (u-k)) by (apply Z.pow_pos_nonneg;lia). nia.
Qed.
Section RowLine.
Variable e : ldat.
Variable W : Z.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Definition massG (c v:Z) : Prop := vL l kp v=c*W.
Definition okG (v:Z) : Prop := dlo e<=v<=dM e /\ LandG (dcl e) P (Z.to_N v) /\ merge_test P (dD0 e) v.
Fixpoint ladderG (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massG (cfL l u k) v /\ ladderG u (S k) t
 end.
Hypothesis HD : LvD e.
Hypothesis H4 : (4<=P)%nat.
Lemma mass_mixG c1 c0 r a : massG c1 r -> massG c0 a -> massG (4*c1-3*c0) (4*r-3*a).
Proof. unfold massG,vL. intros A B. replace ((l-1)*(4*r-3*a)+kp) with (4*((l-1)*r+kp)-3*((l-1)*a+kp)) by ring. rewrite A,B. ring. Qed.
Lemma ok_budgetedG r rs : Forall okG rs -> Forall okG (newL P r rs) -> budgeted e r rs.
Proof.
 intros Frs Fnew. split;[exact HD|]. split;[exact H4|]. split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 Gv).
 - eapply Forall_impl;[|exact Fnew]. intros v (X & Y & _). exact (conj X Y).
Qed.
End RowLine.
End lin3h32_line.

Module lin3h32_rows.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3h30_ladder lin3e39_inst lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values
 lin3e41_fin lin3e302_pure lin3h32_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Definition W2 ka : Z := factor (upperP ka) lam2*(wt 0*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma cf_coef u k : (k<=u)%nat -> coefAt u k=cfL lam3 u k*wt 0.
Proof.
 intro H. unfold coefAt,cfL. replace (wt (u-k)) with (wt (0+(u-k))) by (f_equal;lia). rewrite wt_add. ring.
Qed.
Lemma mass_bridge ka c v : massG (d3K ka 17 17 0) (W2 ka) c v <-> mass ka (c*wt 0) v.
Proof.
 unfold massG,massAt,W2. cbn [dlam dkap d3K]. rewrite <-lam3_T,<-(kap3K_T ka).
 generalize (vL lam3 (kap3K ka) v),(factor (upperP ka) lam2),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)),(wt 0).
 intros V F S0 w. replace (F*(c*w*S0)) with (c*(F*(w*S0))) by ring. tauto.
Qed.
End lin3h32_rows.

Module lin3x17_mark.
Import Znumtheory Zpow_facts lin3k_phi lin3e27_geo lin3e38_k2 lin3e39_inst lin3e302_pure lin3e35_kap lin3e38_lvl lin3e223_place lin3e83_law lin3e20_zone
 lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e503_direct lin3e15_inst lin3e238_range lin3e516_origin lin3e504_hist lin3e554_guard lin3e504_age lin3e511_scale
 lin3e522_origin lin3e508_size lin3e510_size lin3e516_value lin3e516_digit lin3e516_credit lin3e522_turn lin3e522_width lin3e508_dist lin3e493_match
 lin3e516_checkwin lin3e516_unit lin3e92_crossz lin3e9_inv lin3e555_age lin3e511_top lin3s7_blk lin3e40_lvg lin3e596_variation lin3e596_digit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Lemma odd_part e x : (p4 e|1021*x) -> (p4 e|x).
Proof.
 intro H. apply (Gauss _ 1021 _ H). rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Definition strO d j := muL lam3^Z.of_nat j*(boost*(273537564925*muL lam2^Z.of_nat (d-1)*(1479*1021^Z.of_nat (2+2*d)*p4 (23+8*d)))).
Lemma str_scale d j : stretched d j=16336*strO d j.
Proof.
 unfold stretched,bump,lin3h16_e511_scale.weight,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,factorY,strO. rewrite !Nat.sub_0_r.
 replace (2*(10+4*d)+5)%nat with (2+(23+8*d))%nat by lia. rewrite (quad_plus 2). change (p4 2) with 16.
 replace (5+2*d-2)%nat with (S (2+2*d)) by lia. rewrite (Nat2Z.inj_succ (2+2*d)),Z.pow_succ_r by lia. ring.
Qed.
Lemma strO_shape d j : (15|strO d j) /\ (p4 (18+8*d)|strO d j).
Proof.
 destruct (stretched_shape d j) as [A [b B]]. rewrite str_scale in A,B. split.
 - exact (Gauss 15 16336 _ A ltac:(apply Zgcd_1_rel_prime;reflexivity)).
 - apply odd_part. exists b. replace (spanT d) with (2+(18+8*d))%nat in B by (unfold lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr;lia). rewrite quad_plus in B. change (p4 2) with 16 in B. lia.
Qed.
Lemma strO_bound d j : 1<=strO d j /\ 65536*strO d j<=p4 (ageWidth d j).
Proof. destruct (stretched_bound d j) as [B U]. rewrite str_scale in B,U. lia. Qed.
Definition smallO d j := 6400+87*strO d j.
Definition highO d j := 32000+30*strO d j.
Lemma room_O d j : (2<=d /\ j<=d)%nat -> 240*Z.of_nat (ageWidth d j)<=p4 (16+8*d).
Proof.
 intros J. pose proof (room_t (16+8*d-1) ltac:(lia)) as H.
 replace (16+8*d)%nat with (S (16+8*d-1)) by lia.
 rewrite quad_step. unfold ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *. lia.
Qed.
Theorem amountO ka d j : (2<=d /\ j<=d)%nat -> (4<=ka)%nat -> (16+8*d<=ka)%nat ->
 let h:=ageLength ka d j in
 exists x:N, 15*Z.of_N x=smallO d j+p4 ka*highO d j /\
 4*Z.of_N x+20<p4 h /\ (x mod 1024=768)%N /\ okW (lowW x h).
Proof.
 intros J K D. destruct (strO_shape d j) as [A B]. destruct (strO_bound d j) as [B0 U].
 destruct (marker_number 7 11 6400 32000 (16+8*d) ka (ageWidth d j) (strO d j) eq_refl
   ltac:(clear - J D;unfold ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr in *;lia) (room_O d j J) A) as (x & E & X & M & O);[|lia|].
 { apply (Z.divide_trans _ (p4 (2+(16+8*d))));[rewrite (quad_plus 2);apply Z.divide_factor_r|exact B]. }
 exists x. exact (conj E (conj X (conj (M 5%nat ltac:(lia)) O))).
Qed.
Local Notation W2 := lin3h32_rows.W2.
Local Notation cfL := lin3h32_line.cfL.
Lemma massO ka t j : (4<=ka)%nat -> vL lam3 (kap3K ka) (ageValue ka t j)=16336*(cfL lam3 (t+j) j*W2 ka).
Proof.
 intro K. rewrite age_mass. rewrite (lin3e596_base.exact_initial ka K).
 rewrite triple_factor by lia. rewrite <-factor3. unfold anchor. rewrite aged_mass.
 pose proof (due_mass ka 2 0 K) as D. rewrite Nat.add_0_r in D. rewrite D,(lin3h17_limit.seed_scale ka K).
 unfold cfL,W2,lin3h22_values.wt. replace (t+j-j)%nat with t by lia.
 change (Z.of_nat (2-1)) with 1. change (Z.of_nat 2) with 2. change (Z.of_nat (2*0+1)) with 1. change (Z.of_nat (2*0+2)) with 2. rewrite !Z.pow_1_r.
 generalize (factor (upperP ka) lam2),(muL lam3^Z.of_nat j),(lam3^Z.of_nat t),(muL lam2),(lam2^2),(vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
 clear. intros. ring.
Qed.
Lemma mZ_two h : mZ (h+2)=16*mZ h.
Proof. unfold mZ. replace (Z.of_nat (S (h+2))) with (Z.of_nat (S h)+2) by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16. ring. Qed.
(* A value whose mass is the 16336th part of a known one: its own digits, in any row. *)
Lemma part_digits l k D F s h V v u z : rel_prime 4 (15*(l-1)) -> vL l k V=16336*vL l k v ->
 15*(D-V)=F+16336*s+u*mZ (h+2) -> 15*vL l k V= -(l-1)*(16336*s)+z*mZ (h+2) -> exists d, 15*(D-v)=F+s+d*mZ h.
Proof.
 intros C R E M. rewrite mZ_two in E,M. rewrite R in M.
 assert (Q:(p4 (S h) | 15*vL l k v+(l-1)*s)).
 { apply odd_part. exists z. rewrite p4_eq. change (4^Z.of_nat (S h)) with (mZ h). lia. }
 destruct Q as [q Q]. rewrite p4_eq in Q. change (4^Z.of_nat (S h)) with (mZ h) in Q.
 assert (X:(mZ h | 15*(D-v)-(F+s))).
 { apply (Gauss _ (15*(l-1))).
   - exists (15*((l-1)*u*16+z*16-q)). unfold vL in *.
     assert (X:15*((l-1)*D+k)=(l-1)*(F+16336*s+u*(16*mZ h))+15*((l-1)*V+k)) by (rewrite <-E;ring).
     rewrite R in X. transitivity (15*(15*((l-1)*D+k)-15*((l-1)*v+k)-(l-1)*(F+s)));[ring|].
     rewrite X. replace (15*(16336*((l-1)*v+k))) with (-(l-1)*(16336*s)+z*(16*mZ h)) by lia.
     replace (15*((l-1)*v+k)) with (q*mZ h-(l-1)*s) by lia. ring.
   - unfold mZ. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply rel_prime_sym. exact C. }
 destruct X as [d X]. exists d. lia.
Qed.
Lemma residue_of D v A h x z : 15*(D-v)=A+z*mZ h -> 15*x=A -> v mod mZ h=(D-x) mod mZ h.
Proof. intros E X. apply (cancel15 _ _ _ z). replace (15*(D-x-v)) with (15*(D-v)-15*x) by ring. rewrite E,X. ring. Qed.
Lemma hit_of P h b c x y A B u v z : (S h<=P)%nat -> 15*(-3*Z.of_nat P-9-b)=A+u*mZ h -> 15*(-3*Z.of_nat P-9-c)=B+v*mZ h ->
 15*y=A+4*B+285+z*mZ h -> lin3e229_hit.hitY P b c x mod mZ h=y mod mZ h.
Proof.
 intros L E F Y. change (mZ h) with (4^Z.of_nat (S h)) in *. rewrite <-(p4_eq (S h)),lin3h16_e507_bill.hit_low by exact L.
 rewrite p4_eq. apply (cancel15 _ _ _ (z-u-4*v)). unfold mZ. lia.
Qed.
Lemma pairO ka t j h v : (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) v=cfL lam3 (t+j) j*W2 ka ->
 exists z, 15*(skew ka-v)=smallO (2+2*t) j+p4 ka*highO (2+2*t) j+z*mZ h.
Proof.
 intros K W M. destruct (regular_pair ka t j (h+2) K W) as (u & z & E & V). cbv zeta in E,V.
 assert (S0:muL lam3^Z.of_nat j*variation ka (2+2*t)=16336*((87+30*p4 ka)*strO (2+2*t) j)).
 { transitivity ((87+30*p4 ka)*stretched (2+2*t) j);[unfold variation,stretched;ring|]. rewrite str_scale. ring. }
 rewrite S0 in E,V. destruct (part_digits _ _ _ _ _ _ _ v u z multiplier_coprime ltac:(rewrite (massO ka t j K),<-M;reflexivity) E V) as [d D].
 exists d. rewrite D. unfold floorPart,smallO,highO. ring.
Qed.
Theorem residueO ka t j h x v : (4<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat ->
 vL lam3 (kap3K ka) v=cfL lam3 (t+j) j*W2 ka ->
 15*Z.of_N x=smallO (2+2*t) j+p4 ka*highO (2+2*t) j ->
 v mod mZ h=(-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof. intros K W M X. destruct (pairO ka t j h v K W M) as [u E]. exact (residue_of _ _ _ _ _ _ E X). Qed.
Theorem readyO ka t j v :
 (j<=2+2*t)%nat -> (4<=ka)%nat -> (32+16*t<=ka)%nat ->
 vL lam3 (kap3K ka) v=lin3h32_line.cfL lam3 (t+j) j*lin3h32_rows.W2 ka ->
 let h:=ageLength ka (2+2*t) j in
 LvG (ucz3 lin3k_phi.pA) (upstairs ka) h (v mod mZ h)
   lam3 (kap3K ka) (lo3K ka) (M3K ka) false h (D03K ka).
Proof.
 intros R K T Mv h. destruct (amountO ka (2+2*t) j ltac:(lia) K ltac:(lia)) as (x & A & X & F & O).
 assert (U:(2*S (h+2)<=P0K ka /\ ka+1+5<=h)%nat).
 { pose proof (pK_big ka ltac:(lia)). clear - H R K T. unfold h,ageLength,ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr,pK in *. lia. }
 rewrite (residueO ka t j h x v K (proj1 U) Mv A).
 exact (mark_ready _ _ ka 1 h x lam3 (kap3K ka) marks_cz3 ClsOb_cz3 lam3_ge ltac:(lia) ltac:(clear - U;lia) X F O).
Qed.
Theorem markerO ka u k v :
 (4<=ka)%nat -> (3*k<=2*u+2)%nat -> vL lam3 (kap3K ka) v=cfL lam3 u k*W2 ka -> upperBand ka v ->
 lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\ merge_test (upstairs ka) (D03K ka) v.
Proof.
 intros K J Mv B. set (t:=(u-k)%nat). replace u with (t+k)%nat in Mv by (unfold t;lia).
 assert (H:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (le_dec ka (31+16*t)) as [A|A].
 - refine (lin3e522_pattern.class_tests _ v (lvg3_K ka ltac:(lia)) B _).
   unfold c3h,c3K.
   apply (proj2 (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
     ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime)).
   destruct (regular_digit ka t k K) as [z Z0]. rewrite (massO ka t k K),<-Mv in Z0.
   unfold mZ. rewrite <-p4_eq. replace (S (ka+7)) with (ka+8)%nat by lia.
   apply (Z.divide_trans _ (p4 (39+16*t))).
   { exists (p4 (31+16*t-ka)). rewrite <-quad_plus. f_equal. clear - A t;lia. }
   apply odd_part. exists (1+2*z). replace (41+16*t)%nat with (2+(39+16*t))%nat in Z0 by lia. rewrite quad_plus in Z0. change (p4 2) with 16 in Z0. lia.
 - exact (lin3e522_pattern.class_tests (k:=kap3K ka) _ v
     (readyO ka t k v ltac:(unfold t;lia) K ltac:(lia) Mv) B eq_refl).
Qed.
End lin3x17_mark.
