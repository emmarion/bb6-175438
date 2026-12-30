(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e121_to_e202_path e137_to_e293_walk e197_to_e356_size e206_to_e482_bill e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e28_to_e28_merge e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti
 e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e424_to_e580_sound e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route
 e495_to_e498_short e508_to_e510_size e516_to_e581_gate e540_to_e559_prefix e558_to_e583_call e595_to_e595_range
 e83_to_e105_model e89_to_e493_accept h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h50_bridge.
Import Znumtheory Zpow_facts lin3e27_geo lin3e39_link lin3e530_ledger.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma vL_input l k r u : vL l k (inputAt l k r u)=l^Z.of_nat u*vL l k r.
Proof. exact (lin3e523_paid.scaled_mass l k r u). Qed.
Lemma vL_inj l k a b : 2<=l -> vL l k a=vL l k b -> a=b.
Proof. unfold vL. intros L E. nia. Qed.
End lin3h50_bridge.

Module lin3x17_row.
Import lin3e28_cert lin3e41_tow lin3e514_deficit lin3e41_fin lin3e42_fast lin3h32_line lin3e229_hit lin3e39_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lam3.
(* The first and last prices bound a prefix. The same tests apply
   at any marker in range, independently of the number of visits. *)
Definition rowPrefix (e:ldat) (W r:Z) (U:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ 0<=W /\ lin3e587_edge.inRange e r U /\
 lin3e573_order.capital e r=W /\
 (forall u k v, (3*k<=2*u+2)%nat -> massG e W (cfL (dlam e) u k) v ->
   dlo e<=v<=dM e -> okG e v) /\
 (forall u k b c d, (3*k<=2*u+2)%nat -> massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
   0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d)).
End lin3x17_row.

Module lin3h18_call.
Import Znumtheory Zpow_facts lin3e223_place lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h16_e512_turn lin3e41_tow lin3e20_zone lin3e288_reserve
 lin3e558_action lin3h15_e505_pay lin3h16_e507_seq lin3h16_e513_gap lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3e255_tick lin3e503_direct
 lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e259_index lin3e38_fin.
Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
(* Every complete request scans the same writes, whether its continuation
   is a short exit or a transfer to another row. *)
Lemma request_scan k d G :
 let q:=2*d+3 in let rs:=writes k q (S (S d)) in
 4<=k -> rootLimit k q -> ordinary q (lastRow k d G) ->
 lin3e526_scan.scanned (root k) (due k q) rs /\
 lastPaid (upperP k) (due k q) rs=exitPay k q (S (S d)).
Proof.
 intros q rs K T O. rewrite last_shape in O.
 pose proof (proj1 (limit_iff _ _ K) T) as H.
 pose proof (proj2 O) as X. change (S (S d)=markerAt 2 q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [Law Merge].
 assert (U:4<=upperP k) by (unfold upperP,Pnx;lia).
 assert (E:lastPaid (upperP k) (due k q) rs=exitPay k q (S (S d)))
   by exact (last_out k q (S (S d)) K ltac:(unfold q;lia)).
 split;[|exact E]. split.
 - exact (conj (root_ok k ltac:(lia)) (conj U Law)).
 - change (dP (root k)) with (upperP k). rewrite E.
   split;[exact Merge|]. unfold rs,writes. rewrite map_length,seq_length. reflexivity.
Qed.
End Line.
Import lin3e560_gap lin3h17_e512_turn lin3e536_flow lin3e521_scale lin3h16_e512_range lin3h17_e513_gap lin3e42_fast lin3e288_class.
Local Opaque lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation actual_range := (@lin3h17_e557_band.actual_range LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Lemma refund_rich4 ka d :
 4<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof.
 intros K H. pose proof (at_four ka d ltac:(lia) H) as R.
 destruct (proj1 (regular_lands ka d ltac:(lia) R)) as [Y [W _]].
 destruct R as (_ & _ & _ & _ & [X _]).
 exact (rich_return (upperP ka) (payout ka d) (fee ka d) (regA_PL ka 1 ltac:(lia)) X W).
Qed.
Lemma refund_rich ka d :
 5<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof. intro K. exact (refund_rich4 ka d ltac:(lia)). Qed.
(* Every root request has two bounded prices followed by a paid exit.
   This is independent of the date of the row's first visit. *)
Lemma root_prices k d : 4<=k -> rootLimit k (2*d+3) ->
 let P:=upperP k in let a:=exitPay k (2*d) d in let b:=exitPay k (2*d+1) (S d) in
 (0<=a /\ 4*a<=4^Z.of_nat P)%Z /\ (0<=b /\ 4*b<=4^Z.of_nat P)%Z /\
 lin3e526_child.route P (payout k d) (fee k d).
Proof.
 intros K H P a b.
 pose proof (at_four k d K H) as R.
 pose proof (proj1 (regular_lands k d K R)) as Route.
 destruct (actual_range k (2*d) d (2*d+3) K ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A V].
 destruct R as (_ & [B _] & U & _).
 pose proof (max_width _ (root_ok k ltac:(lia))) as W.
 change (4*M2K k<=4^Z.of_nat P)%Z in W.
 split;[unfold a;lia|]. split;[unfold b;lia|exact Route].
Qed.
Lemma short_rest ka d z v :
 4<=ka -> rootLimit ka (2*d+3) ->
 spacing (Pnx (upperP ka)) z -> S (Pnx (upperP ka))+2<=z -> strongPrice z v ->
 narrowSeed (Pnx (upperP ka)) (rest ka d v).
Proof.
 intros K H Sp Lz V. destruct (root_prices ka d K H) as (A & B & L).
 unfold rest,saved. rewrite lock_value.
 exact (proj1 (proj2 (narrow_return (upperP ka) _ _ _ _ _
    (regA_PL ka 1 ltac:(lia)) A B L (strong_band _ _ _ Sp Lz V)))).
Qed.
End Line.
End lin3h18_call.

Module lin3h20_adm.
Import lin3e38_k2 lin3h15_base lin3e288_reserve lin3e549_fee lin3e549_field lin3e549_weight lin3e549_error lin3e39_inst lin3e257_measured
 lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate
 lin3e530_ledger lin3e524_update lin3e523_paid lin3e549_second lin3e578_head.
Local Open Scope nat_scope.
Local Opaque kap2K due.
Section Line.
Context {LINE_ : Line}.
Local Open Scope Z_scope.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Opaque lam3 kap3K.
(* Call u at turn 4u+11 draws its mass from marker 2u+1 at visit 4u+3.
   Both starting lines therefore follow the same geometric recurrence. *)
Lemma call_mass ka u : (4<=ka)%nat -> rootLimit ka (4*S (S u)+2) ->
 vL lam3 (kap3K ka) (@lin3h22_values.amountAt LINE_ ka u)=
 lam3^Z.of_nat u*(factor (upperP ka) lam2*(muL lam2*(lam2^2*vL lam2 (kap2K ka) (due ka 0)))).
Proof.
 intros K L.
 assert (E:@lin3h22_values.amountAt LINE_ ka u =toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka u)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.core0_next ka u),<-(lin3h20_admt.refund_core ka u K). exact (lin3h20_admt.amount_row ka (S u) (refund ka (2*u+2)) K). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.refund_core ka u K). apply (@lin3h18_call.refund_rich4 LINE_ ka (2*u+2) K).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K ltac:(lia) L). }
 pose proof (lin3h20_admt.root_ready_cycle ka u _ K L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e549_field.restored_token (lowD ka 3) (lin3h20_admt.core0 ka u) R)) as M.
 rewrite <-E,as_upper in M. rewrite M.
 change (projected (lowD ka 3) _) with (factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka u)).
 unfold lin3h20_admt.core0,passAt,inputAt.
 rewrite exit_mass,scaled_mass by (unfold lam2;lia).
 rewrite (Z.mul_assoc (muL lam2^Z.of_nat (2*u+1))),mass_powers. change (lamNext lam2) with lam3. ring.
Qed.
End Line.
End lin3h20_adm.

Module lin3e595_mass.
Import lin3e546_gate lin3e549_bounds lin3e549_second lin3e550_scale lin3e523_paid.
Local Open Scope nat_scope.
Lemma normal_refund k u : 4<=k -> Z.to_N (normalGap k u)=@lin3h17_e512_turn.refund false k (2*u+2).
Proof.
 intro K. rewrite (@lin3h20_admt.refund_core false k u K).
 unfold normalGap,lin3e549_field.paidGap. rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
End lin3e595_mass.
