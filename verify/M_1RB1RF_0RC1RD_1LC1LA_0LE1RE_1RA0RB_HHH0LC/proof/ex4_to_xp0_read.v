(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import h95_to_xx3_read e225_to_e226_exit c5_to_xv5_slot e137_to_e293_walk e27_to_e38_up e221_to_e308_gate e227_to_e373_lift
 e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e37_to_e127_toti e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e724_to_xv5_poly e83_to_e105_model e9_to_e16_pi.
From L3 Require lin3e221_loop lin3e705_end lin3e93_sweep lin3h94_tail.
From L3 Require Import e494_to_h10_route exv_to_exv_dates e772_bounds_to_bounds.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w12_rowg.
Import lin3e257_budget lin3e525_tick lin3e724_save lin3e565_seed lin3e41_tow lin3e42_fast lin3e93_sweep lin3e570_row lin3e729_caller lin3e722_price
 lin3ya4_miss1.
Local Opaque rowPrice returnFields p4.
Lemma own_big P b : RegA P -> (0<=b)%Z -> (65*p4 P+4<=Z.of_N (lin3e271_full.middleFee P b))%Z.
Proof.
 intros R B. pose proof (proj1 (lin3e722_place.gain_band P b R B)).
 unfold lin3e271_full.middleFee. rewrite p4_eq,Z2N.id by lia. assumption.
Qed.
(* A visit without a call keeps a slot readable. The price need not be paid:
   a last digit 3 and the bound AP suffice. *)
Theorem slot_next P x v : RegA P -> P mod 4=0 -> (0<=x<=lin3e9_unit.AP P)%Z -> (x mod 4=3)%Z ->
 phaseR v<>3 -> slotOK P v -> slotOK P (nextSlot P x v).
Proof.
 intros R D X M N. pose proof (lin3h78_wide.ap_form _ (proj1 R)). pose proof (lin3e38_sz.A_big _ (proj1 R)). pose proof (lin3f27_link.p4_nonneg P).
 destruct v as [[G [g|]] b];cbn [slotOK nextSlot].
 - destruct b as [w|];[destruct (N eq_refl)|]. intros (_ & (F0 & F1) & Dig). cbn [unitFloor] in *.
   destruct (word_price P g x R D ltac:(lia) ltac:(split;[lia|exact Dig])) as (U & V).
   destruct (lin3e735_fee.middle_band P x R D ltac:(lia) M) as ((_ & B) & C). pose proof (own_big P x R (proj1 X)).
   split;[cbn [unitFloor];lia|]. split;[cbn [unitFloor];lia|]. exact (conj C (conj U (conj (proj1 (proj2 R)) V))).
 - intros (Wide & (F0 & F1) & Dig). pose proof (unit_low P b).
   destruct (lin3v15_empty.hold_cap P G x (proj1 R) ltac:(lia) X) as (_ & Lo & Hi).
   split;[reflexivity|]. split;[lia|]. rewrite (lin3v15_empty.hold_res P G x (proj1 R) ltac:(lia) X). exact Dig.
Qed.
(* A readable slot has the room for that visit. A fee also needs a price below the merge. *)
Lemma slot_room P x G a b : RegA P -> slotOK P (G,a,b) -> phaseR (G,a,b)<>3 -> (0<=x)%Z ->
 (a<>None -> (15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P)%Z) -> slotRoom P x G a b.
Proof.
 intros R W N X Ch. destruct a as [g|].
 - destruct b as [w|];[destruct (N eq_refl)|]. destruct W as (E & (F0 & _) & _). specialize (Ch ltac:(discriminate)).
   split;[reflexivity|]. split;[exact E|]. split;[exact Ch|]. cbn [unitFloor] in F0. rewrite lin3e724_tok.next_square in F0.
   pose proof (lin3e227_room.merge_cap P x R ltac:(unfold lin3e772_index.chargeAt in Ch;lia)) as M. unfold lin3e34_tr.B0of in M. rewrite p4_eq in M.
   destruct (lin3e38_lvk.costs_R P (proj1 R)) as (K & T & _). pose proof (lin3e38_sz.A_big _ (proj1 R)) as A.
   set (w:=(4^Z.of_nat P*4^Z.of_nat P)%Z) in *. assert (1<=w)%Z by (unfold w;nia). assert (w<=w*w)%Z by nia. lia.
 - destruct W as (Wide & _). pose proof (unit_low P b). pose proof (lin3f27_link.p4_nonneg P).
   destruct (lin3f54_fee.cost_band P (proj1 R)) as (T & _). cbn [slotRoom]. lia.
Qed.
Section Slots.
Variables (d:ldat) (r:Z) (j:nat).
Local Notation P := (dP d).
Local Notation price i := (rowPrice d r i).
Hypothesis R : RegA P.
Hypothesis D4 : P mod 4=0.
Hypothesis L : (2<=dlam d)%Z.
Theorem slot_any s u : s<=3 -> u=thirdDate j+s -> (forall i,1<=i<u -> earlyPrice P (price i)) -> slotOK P (returnFields d r u).
Proof.
 intros S3 -> Pay. rewrite (lin3i09_fee.fields_at d r j s S3). induction s as [|s IH].
 - destruct (lin3i49_form.row_gap d r j R D4 L (fun i I=>Pay i ltac:(lia))) as ((A & B) & C).
   pose proof (lin3f54_fee.next_scale P). pose proof (lin3f27_link.p4_nonneg P). pose proof (lin3e714_train.big_price P ltac:(pose proof (proj1 (proj1 R));lia)).
   split;[cbn [unitFloor];lia|]. split;[cbn [unitFloor];lia|exact C].
 - pose proof (lin3h78_wide.ap_form _ (proj1 R)). pose proof (lin3e38_sz.n_A _ (proj1 R)). pose proof (lin3e38_sz.A_big _ (proj1 R)).
   destruct (Pay (s+thirdDate j) ltac:(unfold thirdDate;lia)) as (B & U & D).
   apply (slot_next P (price (s+thirdDate j)) (lin3i09_fee.phase d r j s) R D4 ltac:(lia) D).
   + unfold lin3i09_fee.phase. rewrite lin3e570_quiet.phase_inc by (cbn [phaseR];lia). cbn [phaseR]. lia.
   + exact (IH ltac:(lia) (fun i I=>Pay i ltac:(lia))).
Qed.
End Slots.
End lin3w12_rowg.


Module lin3w11_size.
Import lin3e659_bound lin3e221_loop lin3e699_guard lin3e671_law lin3e223_place lin3e137_cnt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker rootDateO upperP lastTurnO.
(* A date of the root costs four turns, and it lengthens the register by
   P+3 cells, which is four turns less one cell. So the turns left at the
   end and four per date since C make the turns at C, whatever the last
   turn is. They lie between two and three times F=4^(k-2); at level 4 the
   lower bound is exact. There C=50; when 4 divides C, one date more is free. *)
Lemma visits o n j : let k:=level n in let F:=4^(2+n) in let C:=rootDateO o k in let q:=lastTurnO o k in
 let u:=lin3e705_end.turnsLeftO o (S n) (lin3h05_origin.pairsO o j) in
 q<=j<=S q ->
 S j<=4*F /\ F+4<=u /\ 2*F+1<=u+4*(S j-C)<=3*F /\ (C mod 4=0 -> 2*F+5<=u+4*(S j-C)).
Proof.
 intros k F C q u J. assert (K:k=n+4) by (unfold k,level;lia).
 assert (Shift:cntA (S n) o<=cntA (S n) false<=cntA (S n) o+1)
   by (unfold cntA;destruct o;lia).
 pose proof (lin3e700_space.turn_limit o n q (lin3e700_space.turn_room o k ltac:(lia))) as Room.
 unfold lin3h05_origin.pairsO in Room.
 assert (H:lin3h05_origin.pairsO o j=14-2*lin3e368_origin.origin o+4*j /\ lin3e368_origin.origin o<=1) by (split;[reflexivity|destruct o;cbn;lia]).
 pose proof (proj2 (lin3h94_tail.turns_specO o (S n) (lin3h05_origin.pairsO o j) ltac:(lia))) as V. fold u in V.
 assert (1<=lin3e705_end.leftCountO o (S n)<=2)
   by (unfold lin3e705_end.leftCountO;destruct (Nat.even _);lia).
 pose proof (lin3v05_front.cnt_closed (S n)) as M.
 replace (S n+2) with (S (2+n)) in M by lia. rewrite Nat.pow_succ_r' in M. fold F in M.
 destruct (lin3v05_band.level_prices k n K) as (D & _ & _ & _ & _ & _ & _ & I). fold F in D,I.
 destruct (lin3xw9_base.root_dates o k ltac:(lia)) as (RE & _). fold C q in RE.
 destruct (lin3h68_root.root_date o k ltac:(lia)) as (_ & _ & RH & RL). destruct (lin3e699_bound.turn_date o k ltac:(lia)) as (_ & _ & TH & _).
 unfold lin3e83_law.pK in RH,RL,TH. fold C in RH,RL. fold q in TH.
 destruct (lin3e699_bound.seed_bits o) as ((B0 & B1) & _).
 assert (F16:16<=F) by exact (Nat.pow_le_mono_r 4 2 (2+n) ltac:(lia) ltac:(lia)).
 assert (F0:n=0->F=16) by (intros ->;reflexivity). assert (F1:n=1->F=64) by (intros ->;reflexivity).
 pose proof (Nat.div_mod_eq C 4) as C4. clearbody F C q u. assert (Two:n=0 \/ n=1 \/ 2<=n) by (clear;lia). destruct Two as [N|[N|Two]].
 - specialize (F0 N). assert (C=50) by (clear - RH RL B0 B1 D F0 N K;lia). clear RL RH I F1. subst n F C. destruct o;cbn [lin3e368_origin.origin] in H;repeat split;lia.
 - specialize (F1 N). assert (C<=209) by (clear - RH D B1 F1 N K;lia). clear RH I F0. subst n F. repeat split;lia.
 - clear F0 F1. repeat split;lia.
Qed.
(* A register of u turns of X=PK+3 cells, up to its tag and the front,
   then lies between the contact size and five times that, after g dates
   of the root as well. *)
Lemma cost F X T P C g u w :
 16<=F -> 100*F<=X -> P+4=4*X -> F*(X-3)<=T -> T+3<=F*X ->
 C+g<=4*F -> F+4<=u -> 2*F+1<=u+4*g<=3*F ->
 u*X+X+g<=w<=u*X+8*F+16*X+60 ->
 T+P+7<=w /\ 4*T+P+16<=2*(w+g*(P+3)) /\ w+(g*(P+3)+C+3*P+12)<=5*T.
Proof.
 intros F16 XF PX LT HT G U [L H] W.
 pose proof (Nat.mul_le_mono_r _ _ X U).
 pose proof (Nat.mul_le_mono_r _ _ X L).
 pose proof (Nat.mul_le_mono_r _ _ X H).
 pose proof (Nat.mul_le_mono_r 16 F X F16).
 assert (E:g*(P+3)+g=4*(g*X)) by (clear - PX;nia).
 rewrite Nat.mul_sub_distr_l in LT.
 rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc in *.
 repeat split;lia.
Qed.
End lin3w11_size.
