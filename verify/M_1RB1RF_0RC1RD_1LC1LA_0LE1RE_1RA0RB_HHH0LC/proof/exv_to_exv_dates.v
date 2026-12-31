(* 3 former files, each a module of its old name. *)
From L3 Require Import e270_land_to_land e221_to_e308_gate e235_to_x75_room e37_to_e127_toti f57_to_xw7_clock e415_to_e415_join e270_to_e615_leaf
 e311_to_e525_entry e556_to_i44_tape e772_bounds_to_bounds e318_to_i23_rows e39_to_w48_pow e445_to_i49_final e495_to_e498_short e573_to_e601_four
 e623_to_w03_size e726_to_xu2_inst e83_to_e105_model.
From Coq Require Import Arith List NArith ZArith Lia.
Import lin3e83_law.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xw9_base.
Import lin3e547_unit.
(* The root gains almost 37 bits a date and the blocks at most 36, and
   their distances to the ceilings differ by at most 40 bits. The first
   unpaid date C of the root is at least 50. So C comes no later than the
   last turn, and when it is that turn, the root is six bits past its
   limit, which covers the toll. *)
Theorem root_dates o k : let C:=lin3e671_law.rootDateO o k in let q:=lin3e699_guard.lastTurnO o k in (4<=k)%nat ->
 (C<=q)%nat /\ (C=q ->
 lin3e227_upper.tollL (lin3e223_place.upperP k)<=lin3e570_row.rowPrice (lin3e255_tick.root k) (lin3e636_base.before o k) C).
Proof.
 intros C q K. destruct (lin3h68_root.root_date o k K) as (_ & _ & Hi & _). destruct (lin3e699_bound.turn_date o k K) as (_ & _ & _ & Turn).
 pose proof (proj2 (lin3h70_root.origin_age o k K)) as Age. fold C in Hi,Age. fold q in Turn. split;[lia|]. intro Same.
 assert (Past:32*(pK k+(lin3e699_bound.seedBits o+7))<1183*Z.of_nat C+32*(2*Z.of_nat k+130)) by lia. clear Hi Turn Age Same.
 destruct (lin3e699_bound.seed_bits o) as ((N & _) & _ & S).
 pose proof (lin3e699_guard.factor_range o) as F. set (e:=lin3e699_bound.seedBits o) in *. set (G:=lin3h17_e546_gate.increase C).
 pose proof (proj2 (lin3e547_bounds.ceiling_bounds k ltac:(lia))) as [Lim _]. pose proof (proj1 (initial_ratio k ltac:(lia))) as X.
 rewrite Z.pow_add_r in S by lia. assert (Late:2^(e+7)*lin3h17_e546_gate.limitMass k<G*lin3h17_e546_gate.startMass false k).
 { apply Z.nle_gt. intro L. pose proof (proj1 (lin3e547_bounds.root_bits k C (e+7) ltac:(lia) ltac:(lia)) L). lia. }
 rewrite (lin3h68_root.mass_scale o k ltac:(lia)),Z.pow_add_r in Late by lia.
 apply (proj2 (lin3e586_gain.price_order lin3e27_geo.lam2 (lin3e38_k2.kap2K k) _ _ ltac:(unfold lin3e27_geo.lam2;lia))).
 refine (Z.le_trans _ _ _ _ (Z.eq_le_incl _ _ (eq_sym (lin3e648_root.mass o k K C)))). fold G.
 pose proof (lin3w13_rootg.toll_mass _ (lin3w13_rootg.root_bounds k K)) as Toll.
 set (l:=lin3h17_e546_gate.limitMass k) in *. set (y:=G*lin3h17_e546_gate.startMass o k) in *.
 assert (64*l<y) by nia. unfold lin3e27_geo.lam2 in *. lia.
Qed.
End lin3xw9_base.

Module lin3e653_start.
(* The dates of the table. The root is the entry 0, with its last turn q
   as the deadline. Every entry stops at the first date whose price is
   past its bound, or at its deadline. The next entry is visited once
   for each complete block of four dates after date 9. The last date of a
   block is 0 mod 4, and its price is bounded by what a call can cost, not
   by the ceiling. *)
Import lin3e565_tail lin3e653_find lin3e41_tow lin3e570_row lin3e588_cost lin3e636_base.
Local Open Scope nat_scope.
Notation tier := lin3e41_tow.mkLd.
Definition callable d x := (15*lin3e772_index.chargeAt (dP d) x<=352*4^Z.of_nat (dP d))%Z.
Section Table.
Variables (o:bool) (k q:nat).
Definition priceOf i u := rowPrice (tier k i) (stackValue o k i) u.
Definition within i u := let d:=tier k i in let x:=priceOf i u in
 if u mod 4=?0 then (15*lin3e772_index.chargeAt (dP d) x<=?352*4^Z.of_nat (dP d))%Z else (x<=?dM d)%Z.
Fixpoint dueAt i := match i with 0=>q | S j=>thirdLength (boundary_at (within j) (dueAt j)) end.
Definition stopAt i := boundary_at (within i) (dueAt i).
Lemma paid_within i u : (priceOf i u<=dM (tier k i))%Z -> within i u=true.
Proof.
 intro H. unfold within. destruct (u mod 4=?0);apply Z.leb_le;[|exact H].
 unfold dM,dD0 in H. pose proof (Z.mul_div_le (4^Z.of_nat (dP (tier k i))-(12*Z.of_nat (dP (tier k i))+16)) 4 ltac:(lia)).
 pose proof (Z.pow_nonneg 4 (Z.of_nat (dP (tier k i))) ltac:(lia)). unfold lin3e772_index.chargeAt. lia.
Qed.
Lemma unpaid_call i u : within i u=true -> (dM (tier k i)<priceOf i u)%Z -> u mod 4=0 /\ callable (tier k i) (priceOf i u).
Proof.
 unfold within,callable. intros W H. destruct (Nat.eqb_spec (u mod 4) 0) as [M|M];apply Z.leb_le in W;[exact (conj M W)|lia].
Qed.
Lemma stop_spec i : let u:=stopAt i in
 u<=dueAt i /\ (u<dueAt i -> (dM (tier k i)<priceOf i u)%Z /\ (u mod 4=0 -> ~callable (tier k i) (priceOf i u))) /\ forall t,t<u -> within i t=true.
Proof.
 intro u. destruct (boundary_spec (within i) (dueAt i)) as (B & Stop & Paid).
 split;[exact B|]. split;[|exact Paid].
 intro L. destruct Stop as [E|H];[exact (False_rect _ (Nat.lt_neq _ _ L E))|]. fold (stopAt i) in H. fold u in H. split.
 - apply Z.nle_gt. intro C. rewrite (paid_within i u C) in H. discriminate.
 - intros M C. unfold within in H. rewrite M in H. apply Z.leb_gt in H. unfold callable in C. lia.
Qed.
Hypothesis K : 4<=k.
(* The date after an unpaid call pays the toll. So the call was the last
   visit before the stop. *)
Lemma after_call i v : i+3<=k -> within i v=true -> (dM (tier k i)<priceOf i v)%Z -> (lin3e227_upper.tollL (dP (tier k i))<=priceOf i (S v))%Z.
Proof.
 intros I W H. destruct (unpaid_call i v W H) as (M & _). pose proof (Nat.div_mod_eq v 4).
 pose proof (lin3e766_growth.next_toll _ _ v (v/2) (lin3i37_row.rect_viable _ _ _ _ (lin3e648_mark.inward o k i ltac:(lia) I))
   (lin3e669_origin.turn_rate i) (lin3e669_origin.table_rapid k i ltac:(lia)) (lin3w11_rows.half_le v) H) as T.
 unfold priceOf. change (lin3e227_upper.tollL (dP (tier k i))<=lin3e573_order.valueAt (tier k i) (stackValue o k i) (S v) (S v/2))%Z.
 replace (S v/2) with (v/2);[exact T|]. replace (v/2) with (2*(v/4)) by (apply (Nat.div_unique _ _ _ 0);lia). apply (Nat.div_unique _ _ _ 1);lia.
Qed.
Lemma paid_before i u v : i+3<=k -> (forall t,t<u -> within i t=true) -> S v<u -> (priceOf i v<=dM (tier k i))%Z.
Proof.
 intros I W L. apply Z.nlt_ge. intro H. pose proof (after_call i v I (W v ltac:(lia)) H) as T.
 destruct (unpaid_call i v (W v ltac:(lia)) H) as (M & _). pose proof (Nat.div_mod_eq v 4).
 destruct (lin3e669_origin.table_rapid k i ltac:(lia)) as (_ & _ & _ & A & B & _).
 destruct (unpaid_call i (S v) (W (S v) L) ltac:(lia)) as (M1 & _). pose proof (Nat.div_mod_eq (S v) 4). lia.
Qed.
(* The root stops at its first unpaid date C, or one date later when it can call at C. *)
Lemma root_stop : let C:=lin3e671_law.rootDateO o k in C<=q -> C<=stopAt 0<=S C /\ (stopAt 0=S C -> C mod 4=0).
Proof.
 intros C L. destruct (lin3h68_root.root_date o k K) as (_ & Low & _). fold C in Low.
 pose proof (lin3e648_root.over o k K : (dM (tier k 0)<priceOf 0 C)%Z) as Over.
 destruct (stop_spec 0) as (B & Stop & Paid). change (dueAt 0) with q in B,Stop. set (u:=stopAt 0) in *.
 assert (A:C<=u).
 { apply Nat.nlt_ge. intro H. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (proj1 (Stop ltac:(lia))) (proj1 (lin3e648_root.limit o k K u) (Low u H)))). }
 split;[split;[exact A|]|].
 - apply Nat.nlt_ge. intro H. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Over (paid_before 0 u C ltac:(lia) Paid H))).
 - intro E. exact (proj1 (unpaid_call 0 C (Paid C ltac:(lia)) Over)).
Qed.
End Table.
End lin3e653_start.

Module lin3xw7_top.
Import lin3e641_seed lin3e39_inst.
Local Opaque lamT kapT.
Import lin3e653_start.
Local Open Scope nat_scope.
Import lin3e565_tail.
(* Every entry is paid through the date bound_age (k-3-i). *)
Lemma paid_through o k i t : 4<=k -> i+3<=k -> t<=bound_age (k-3-i) -> (priceOf o k i t<=lin3e41_tow.dM (tier k i))%Z.
Proof.
 intros K I T. exact (proj2 (lin3e570_block.price_bounds _ _ _
   (lin3ex6u_c_h50_bridge.rect_fund _ _ _ _ (lin3e648_mark.inward o k i ltac:(lia) I) t T))).
Qed.
(* The first unpaid date C of the root determines the dates of all rows
   above it. An entry stops after its last paid date, since the next one is
   due after its own. The upper bound of the root contracts by four from
   row to row: the last row below the contact row stops before 52. *)
Theorem calendar o k q : let C:=lin3e671_law.rootDateO o k in 4<=k -> C<=q ->
 (C<=stopAt o k q 0<=S C /\ (stopAt o k q 0=S C -> C mod 4=0)) /\ (forall i,i+3<=k -> lin3xw7_clock.dateOK k i (stopAt o k q i)) /\
 forall i,i+4<=k -> stopAt o k q i+3<55*4^(k-4-i).
Proof.
 intros C K L.
 assert (Low:bound_age (k-3-0)<C).
 { apply Nat.nle_gt. intro H. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _
     (lin3e648_root.over o k K) (paid_through o k 0 C K ltac:(lia) H))). }
 pose proof (root_stop o k q K L) as Root.
 assert (Late:forall i,i+3<=k -> lin3xw7_clock.dateOK k i (stopAt o k q i)).
 { unfold lin3xw7_clock.dateOK. induction i as [|i IH];intro I;[exact (Nat.lt_le_trans _ _ _ Low (proj1 (proj1 Root)))|]. specialize (IH ltac:(lia)).
   apply Nat.nle_gt. intro H. refine (Z.lt_irrefl _ (Z.lt_le_trans _ _ _
     (proj1 (proj1 (proj2 (stop_spec o k q (S i))) (Nat.le_lt_trans _ _ _ H _))) (paid_through o k (S i) _ K ltac:(lia) H))).
   change (dueAt o k q (S i)) with (thirdLength (stopAt o k q i)). unfold thirdLength.
   replace (k-3-i) with (S (k-3-S i)) in IH by lia. cbn [bound_age] in IH. apply Nat.div_le_lower_bound;lia. }
 split;[exact Root|]. split;[exact Late|]. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. pose proof (proj2 (proj1 Root)). pose proof (lin3v05_band.p0_pow k ltac:(lia)). destruct (lin3h68_root.root_date o k K) as (_ & _ & Hi & _). fold C in Hi.
   assert (E:4^k=256*4^(k-4)) by (change 256 with (4^4);rewrite <-Nat.pow_add_r;f_equal;lia).
   pose proof (Nat.pow_nonzero 4 (k-4) ltac:(lia)). destruct (lin3e699_bound.seed_bits o) as ((_ & B) & _). unfold pK in Hi. lia.
 - specialize (IH ltac:(lia)). replace (k-4-i) with (S (k-4-S i)) in IH by lia. rewrite Nat.pow_succ_r' in IH.
   pose proof (proj1 (stop_spec o k q (S i))) as B. change (dueAt o k q (S i)) with (thirdLength (stopAt o k q i)) in B.
   pose proof (Late i ltac:(lia)) as F. unfold lin3xw7_clock.dateOK in F. pose proof (lin3e641_seed.age_floor (k-3-i)).
   unfold thirdLength in B. pose proof (Nat.Div0.mul_div_le (stopAt o k q i-9) 4). lia.
Qed.
(* The root pays its toll when it stops at its last turn. *)
Lemma root_tied o k : 4<=k -> let q:=lin3e699_guard.lastTurnO o k in stopAt o k q 0=q ->
 (lin3e227_upper.tollL (lin3e41_tow.dP (tier k 0))<=priceOf o k 0 (stopAt o k q 0))%Z.
Proof.
 intros K q E. destruct (lin3xw9_base.root_dates o k K) as (L & Tie). fold q in L,Tie. set (C:=lin3e671_law.rootDateO o k) in *.
 destruct (root_stop o k q K L) as ((A & B) & _). fold C in A,B.
 destruct (Nat.eq_dec q C) as [D|N];[rewrite E,D;exact (Tie (eq_sym D))|].
 replace (stopAt o k q 0) with (S C) by lia.
 exact (after_call o k K 0 C ltac:(lia) (proj2 (proj2 (stop_spec o k q 0)) C ltac:(lia)) (lin3e648_root.over o k K)).
Qed.
End lin3xw7_top.
