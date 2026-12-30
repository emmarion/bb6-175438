(* 5 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow
 e481_to_e597_fixed e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h17_limit.
Import lin3e227_relay lin3e259_index lin3e27_geo lin3e38_k2 lin3e92_inv lin3e504_hist lin3e525_plan lin3e546_gate lin3e550_scale
 lin3h14_line lin3h15_e504_hist lin3h15_e525_plan lin3h17_e546_gate.
Local Open Scope Z_scope.
Lemma due_line ka Q : @lin3h15_e504_hist.due true ka Q=balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
Lemma seed_scale ka : (4<=ka)%nat ->
 vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)=16336*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0).
Proof.
 intro K. rewrite (due_line ka 0),lin3e525_plan.amount_at.
 replace (20+8*0)%nat with (17+3)%nat by reflexivity. replace (3+2*0)%nat with (S 2) by reflexivity.
 replace (17+8*0)%nat with 17%nat by reflexivity. replace (2+2*0)%nat with 2%nat by reflexivity.
 apply shift_mass;[lia|unfold expOK;lia].
Qed.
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
Local Notation starting_at := (@lin3h15_e504_hist.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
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
End Line.
End lin3h20_admt.

Module lin3h22_values.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h15_base lin3e525_tick lin3e504_age lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h15_e505_pay lin3h16_e507_seq
 lin3h16_e512_turn lin3h17_e512_turn lin3h20_admt.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Definition amountAt ka u := further (upperP ka) (exitPay ka (2*(2*S u+2)+3) (S (S (2*S u+2)))) (fee ka (2*S u+2))
 (far ka (2*S u+2) (refund ka (2*u+2))).
End Line.
End lin3h22_values.

Module lin3h32_line.
Import Znumtheory Zpow_facts lin3e41_tow lin3e34_tr lin3e27_geo lin3e525_tick lin3e15_ucls lin3e503_direct.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Notation cfL := lin3e555_order.gainAt.
Lemma cf_zero l u : cfL l u 0=l^Z.of_nat u.
Proof. unfold cfL. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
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
End RowLine.
End lin3h32_line.

Module lin3h32_rows.
Import lin3e38_k2 lin3e39_inst lin3e223_place lin3e27_geo lin3e302_pure.
Local Open Scope Z_scope.
Definition W2 ka : Z :=
 factor (upperP ka) lam2*(muL lam2*(lam2^2*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))).
Definition money k := lin3w11_mass.massAt k (W2 k).
(* The 16,336 ratio at the root survives every child step. *)
Lemma row_mass k i : (4<=k)%nat -> 16336*money k i=lin3w11_mass.massR k i.
Proof.
 intro K. unfold money,lin3w11_mass.massR. rewrite <-lin3w11_mass.mass_scale.
 f_equal. unfold W2,lin3e549_second.basePrice,lin3e547_product.startMass.
 rewrite (lin3h17_limit.seed_scale k K). ring.
Qed.
End lin3h32_rows.
