(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e222_to_e364_carry e224_to_e483_uniform
 e227_to_e335_child e229_to_e233_mark e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e372_to_e595_return e38_to_e579_speed
 e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e527_to_e595_birth e536_to_e564_small e544_to_h24_row e547_to_h17_limit
 e74_to_e196_spill.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e279_law.
Import lin3e221_loop lin3e277_live lin3e259_block lin3e263_scheme lin3e264_layout lin3e279_suffix lin3e263_age lin3r_rules lin3b2_rle lin3e227_relay
 lin3e224_rear lin3e230_loop lin3e279_rows.
Local Open Scope nat_scope.
Definition sent_turn n N l d f p A b Q top span gap v dst :=
 let ka:=level n in let ds:=layout d f p b Q in
 let ss:=buildAt ds (established A 1 b) Q (currentR ka A Q) top in
 let k:=pairsAt A Q in let i:=indexAt A Q in let t:=waitingAt A Q in
 exists u x, carryData ka (nextEight i) (twoExtra t) u x /\
 sent_rows ds ss (balanceAt ka i t) u x (relayLeft ka N k i t l) span gap v dst.
Local Opaque lin3e277_rows.stopped_rows sent_rows buildAt.
Theorem turn_send n N l Rt d f p A b Q top span gap v c :
 train_room (child_size (layout d f p b Q)) span gap v ->
 den Rt 0inf=train_suffix span gap v ->
 stopped_turn n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->* dst /\ sent_turn n N l d f p A b Q top span gap v dst.
Proof.
 intros H E (u & x & C & T).
 destruct (rows_send _ _ _ _ _ _ _ _ _ _ _ H E T) as (dst & Path & Sent).
 exists dst. split;[exact Path|]. exists u,x. exact (conj C Sent).
Qed.
Local Opaque lin3e264_step.compactInv stopped_turn stop_turn lin3e137_cnt.cntA train_room.
End lin3e279_law.

Module lin3e528_scale.
Import lin3e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Lemma append_calls ka p q Q v z w t a b :
 calls ka Q p v z w t -> calls ka (Q+p) q w t a b ->
 calls ka Q (p+q) v z a b.
Proof.
 revert Q v z. induction p as [|p IH];intros Q v z.
 - intros [-> ->]. rewrite Nat.add_0_r. auto.
 - intros (x & A & L) T. exists x. split;[exact A|].
   apply IH;[exact L|]. replace (S Q+p) with (Q+S p) by lia. exact T.
Qed.
End lin3e528_scale.

Module lin3e595_handoff.
Import lin3e42_fast lin3e288_class lin3r_rules lin3e255_tick lin3e38_fin lin3e223_place lin3e549_bounds lin3e548_count lin3e550_scale lin3e505_step
 lin3e540_entry lin3e540_touch lin3e227_start lin3e540_blocks lin3e532_entry lin3e543_form lin3e476_step lin3e34_tr lin3e227_room lin3e558_chain
 lin3e525_depth lin3e514_refresh lin3e514_link lin3e514_place lin3e512_turn lin3e527_four lin3e528_scale lin3e221_loop lin3e525_plan lin3e559_bill
 lin3e559_return lin3e595_bills lin3e559_prefix lin3e559_entry lin3e560_gap lin3e595_birth lin3e595_return lin3e595_start.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_bank k v :
 6<=k -> loaded k v -> fundsAt k 4 (refreshed 2 v).
Proof.
 intros K L. pose proof (proj2 (regular_load k v ltac:(lia) L)) as B.
 change (B0of (upperP k) (M2K k)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL k 1 ltac:(lia)).
 - exact (max_width _ (root_ok k 0 0 0 ltac:(lia))).
 - lia.
Qed.
Theorem regular_prefix k j :
 6<=k -> openingFour k j -> loaded k (firstToken k j) ->
 exists z, byCall k j 0 false (jump_at k) z /\ tl z=firstAbove k j.
Proof.
 intros K O L. set (v:=firstToken k j) in *.
 set (t:=lastRow k 4 (refund k 2)).
 assert (C:calls k 4 7 (refreshed 2 v) [] t [placed k 2 v]).
 { exact (append_calls k 4 3 4 _ _ _ _ _ _
    (priced_birth k 2 v K (safe_small k 7 ltac:(lia) ltac:(lia)) L)
    (three_calls k 4 (refund k 2) [placed k 2 v])). }
 destruct (priced_bills k 4 7 (refreshed 2 v) [] t [placed k 2 v] ltac:(lia) (safe_small k 11 ltac:(lia) ltac:(lia))
   (conj eq_refl eq_refl) (regular_bank k v K L) C) as (T & _).
 exists (line k 11 t [placed k 2 v]). split;[|reflexivity].
 unfold byCall. rewrite (after_short k j ltac:(lia) O).
 exact (regular_schedule _ _ _ _ _ T false (jump_at k)).
Qed.
Lemma priced_visits n Fb i j q a p z c :
 let k:=level n in 6<=k -> p+3<=i -> 1<=q ->
 schedule k 0 q true (firstHeight k) (zStart k j) a p z ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i q a p z dst.
Proof.
 intros k K B H T F. destruct q as [|q];[lia|].
 pose proof (proj2 (reserve_for_room n q j a p z ltac:(fold k;lia) T)) as R.
 exact (funded_blocks (S q) H n Fb i 0 true (firstHeight k) (zStart k j) a p z c
   (earlier_room n (0+S q-1) (S q) ltac:(lia) R) B T F).
Qed.
Lemma priced_call n Fb i j u a p z c :
 let k:=level n in 6<=k -> p+3<=i -> openingFour k j ->
 byCall k j u a p z ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 exists dst, c -[tm]->+ dst /\ stage n Fb i (callDate u) a p z dst.
Proof.
 intros k K B O T F. unfold byCall in T. unfold openingFour in O.
 pose proof (concat_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ O T) as D.
 replace (4+(callDate u-4)) with (callDate u) in D by (unfold callDate;lia).
 exact (priced_visits n Fb i j (callDate u) a p z c K B ltac:(unfold callDate;lia) D F).
Qed.
Theorem regular_handoff n i src :
 let k:=level n in 6<=k -> entryAt n i src ->
 exists j, strongPrice (jump_at k) (firstToken k j) /\ atHandoff n i src j /\ runsCalls n i src j.
Proof.
 intros k K A.
 destruct (priced_start n i src ltac:(fold k;lia) A) as (j & c & Seed & P & F).
 destruct A as (bare & q & gd & (_ & _ & G) & Id & _).
 fold k in G. assert (B:jump_at k+3<=i) by (clear - G Id;lia).
 pose proof (regular_priced n _ i j c K B Seed F) as Y0.
 pose proof (proj1 Y0) as L.
 assert (O:openingFour k j) by exact (regular_opening n j K Seed).
 destruct (regular_prefix k j K O L) as (z & T & E).
 destruct (priced_call n _ i j 0 false (jump_at k) z c ltac:(lia) B O T F) as (dst & R & S0).
 exists j. split;[exact Y0|]. split.
 2:{ intros u b e y H V.
     destruct (priced_call n _ i j u b e y c ltac:(lia) H O V F) as (d & X & Y).
     exists d. exact (conj (progress_trans _ _ _ _ P X) Y). }
 split;[exact (conj (proj1 Seed) (fun _=>Seed))|]. split;[exact L|]. split;[exact O|].
 exists z. split;[exact T|]. split;[exact E|]. exists dst.
 exact (conj (progress_trans _ _ _ _ P R) S0).
Qed.
End Far.
End lin3e595_handoff.

Module lin3h90_tick.
Import lin3e544_head lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3h15_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Lemma solid_less ka Q m j : j<=m -> lin3e544_head.solid (upperP ka) (writes ka Q m) ->
 lin3e544_head.solid (upperP ka) (writes ka Q j).
Proof.
 unfold lin3e544_head.solid,writes. rewrite !Forall_map,!Forall_forall. intros J H x I.
 apply H. apply in_seq. apply in_seq in I. lia.
Qed.
End Line.
Import lin3e525_pass lin3e255_tick lin3h15_e525_root lin3e505_clock lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e259_index lin3h15_e505_clock lin3h17_e546_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem last_tick ka Q v (z t:list lev) :
 6<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v -> call ka Q v z t ->
 ordinary (S Q) (advance ka Q v) /\ fundsAt ka (S Q) (advance ka Q v) /\
 bills ka Q 1 (line ka Q v z) (line ka (S Q) (advance ka Q v) t).
Proof.
 intros K H O B C.
 destruct (lin3x03_u_e595_bills.priced_tick ka Q v z t K H O B C) as [F Step]. rewrite amount_at in Step.
 split;[exact (next_ordinary ka Q v O)|]. split;[exact F|].
 exists (line ka (S Q) (advance ka Q v) t). split;[exact Step|reflexivity].
Qed.
Lemma next_solid ka Q m G a b :
 6<=ka -> rootLimit ka Q -> ordinary Q (m,G,a,b) ->
 lin3e544_head.solid (upperP ka) (writes ka (S Q) (S m)).
Proof.
 intros K H O. pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L _].
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 pose proof (proj2 (lin3e544_head.budget_solid (root ka 0 0 0) (due ka Q) (writes ka Q m)
   (conj (lin3e255_tick.root_ok ka 0 0 0 ltac:(lia)) (conj U (lin3e525_pass.lower_tested _ _ _ _ _ U L))))) as S1.
 change (dP (root ka 0 0 0)) with (upperP ka) in S1. rewrite rewrite_row in S1 by assumption. exact S1.
Qed.
End Line.
End lin3h90_tick.
