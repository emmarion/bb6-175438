(* The first unpaid date of the root and the cut of every row above it. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require contact_height mass_growth price_charge_at root_last_turn root_turn row_order row_prefix row_price_bounds row_tenth row_turns
 token_formula visit_step.
From L3 Require Import cut_date root_amount row_table strip_row token_balance register_size.

Module cut_root.
Import token_formula.
Local Open Scope Z_scope.
(* The root gains almost 37 bits a date and the blocks at most 36, and
   their distances to the ceilings differ by at most 36 bits. The first
   unpaid date C of the root is at least 50. So C comes no later than the
   last turn, and when it is that turn, the root is six bits past its
   limit, which covers the toll. *)
Theorem root_dates o k : let C:=row_turns.rootDateO o k in let q:=row_turns.lastTurnO o k in (4<=k)%nat ->
 (C<=q)%nat /\ (C=q ->
 token_balance.tollL (pair_place.upperP k)<=row_turns.rowPrice (row_table.root k) (root_amount.before o k) C).
Proof.
 intros C q K. destruct (root_last_turn.root_date o k K) as (_ & _ & Hi & _). destruct (root_last_turn.turn_date o k K) as (_ & _ & _ & Turn).
 pose proof (root_last_turn.origin_age o k K) as Age. fold C in Hi,Age. fold q in Turn. split;[lia|]. intro Same.
 set (G:=root_amount.increase C).
 pose proof (proj1 (proj2 (root_turn.ceiling_bounds k ltac:(lia)))) as Lim. pose proof (proj1 (proj1 (root_turn.root_ratio o k ltac:(lia)))) as X.
 assert (Late:2^7*root_amount.limitMass k<G*root_amount.startMass o k).
 { apply Z.nle_gt. intro L. pose proof (proj1 (root_turn.root_bits o k C 7 ltac:(lia) ltac:(lia)) L). lia. }
 apply (proj2 (row_order.price_order mass_growth.lam2 (row_price_bounds.kap2K k) _ _ ltac:(unfold mass_growth.lam2;lia))).
 refine (Z.le_trans _ (G*root_amount.startMass o k) _ _ (Z.eq_le_incl _ _ (eq_sym (row_order.mass_mark (row_table.root k) (root_amount.before o k) C (C/2))))).
 pose proof (strip_row.toll_mass _ (strip_row.root_bounds k K)) as Toll.
 set (l:=root_amount.limitMass k) in *. set (y:=G*root_amount.startMass o k) in *.
 unfold mass_growth.lam2 in *. lia.
Qed.
End cut_root.

Module cut_table.
Import token_formula row_turns row_table row_tenth root_turn.
Local Open Scope nat_scope.
(* The dates of the table. The root is the entry 0, with its last turn q
   as the deadline. Every entry makes ordinary visits up to the first date
   whose price is too high for one, or up to its deadline. That price may lie
   above the ceiling. The next entry is visited once for each complete block
   of four dates after date 9. *)
Notation tier := row_table.mkLd.
Notation callable := price_charge_at.callable.
(* What an ordinary visit asks of the price at the date u: it is at most AP, and at an even date, where the slot holds a fee, a call can cost it. *)
Definition within d r u := let x:=rowPrice d r u in
 if u mod 2=?0 then (15*price_charge_at.chargeAt (dP d) x<=?352*p4 (dP d))%Z else (x<=?price_register.AP (dP d))%Z.
Section Dates.
Variables (d:ldat) (r:Z).
Hypothesis V : row_order.viable d r.
Let Ceil := row_order.toll_ratio d (proj1 V).
Lemma within_price u : within d r u=true -> (rowPrice d r u<=price_register.AP (dP d))%Z /\ (u mod 2=0 -> callable (dP d) (rowPrice d r u)).
Proof.
 pose proof (proj1 (proj1 (proj1 V)) : size_costs.RegSz (dP d)) as R. pose proof (size_costs.A_big _ R). pose proof (register_size.L_A (dP d)). pose proof (row_tenth.ap_form _ R).
 unfold within,price_charge_at.callable,price_charge_at.chargeAt. destruct (Nat.eqb_spec (u mod 2) 0) as [M|M];intro C;apply Z.leb_le in C;[split;[lia|exact (fun _=>C)]|exact (conj C (fun E=>False_ind _ (M E)))].
Qed.
(* The first date whose visit is not ordinary: the price is above the ceiling, at an odd date above AP, and at an even one above the limit of a call. *)
Lemma past u : within d r u=false -> (dM d<rowPrice d r u)%Z /\ if u mod 2=?0 then ~callable (dP d) (rowPrice d r u) else (price_register.AP (dP d)<rowPrice d r u)%Z.
Proof.
 pose proof (visit_step.visit_slot.paid_calls d (rowPrice d r u)) as Pay. unfold within,price_charge_at.callable in *. destruct (u mod 2=?0);intro H;apply Z.leb_gt in H;split;lia.
Qed.
(* The price of a row grows at least fifty times from one date to the next, also where a new marker comes in. So the date after an unpaid
   one pays the toll, and an unpaid visit can only be the last one before the cut. *)
Lemma after_unpaid v : (dM d<rowPrice d r v)%Z -> (token_balance.tollL (dP d)<=rowPrice d r (S v))%Z.
Proof.
 intro H. change (dM d<row_order.valueAt d r v (v/2))%Z in H. change (token_balance.tollL (dP d)<=row_order.valueAt d r (S v) (S v/2))%Z.
 pose proof (mass_gain.half_le v) as Hv. pose proof (row_order.mark_grows d r v (v/2) V Hv) as G.
 pose proof (row_order.adjacent d r (S v) (v/2) ltac:(lia)) as A. cbn [pred] in A.
 assert (E:S v/2=v/2 \/ S v/2=S (v/2)) by (pose proof (Nat.div_mod_eq v 2);pose proof (Nat.div_mod_eq (S v) 2);pose proof (Nat.mod_upper_bound v 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S v) 2 ltac:(lia));lia).
 destruct E as [->| ->];lia.
Qed.
Lemma paid_before u v : (forall t,t<u -> within d r t=true) -> S v<u -> (rowPrice d r v<=dM d)%Z.
Proof. intros W L. apply Z.nlt_ge. intro H. pose proof (after_unpaid v H). pose proof (proj1 (within_price (S v) (W _ L))). lia. Qed.
End Dates.
Section Table.
Variables (o:bool) (k q:nat).
Local Notation priceOf i := (rowPrice (tier k i) (stackValue o k i)).
Local Notation held i := (within (tier k i) (stackValue o k i)).
Fixpoint dueAt i := match i with 0=>q | S j=>thirdLength (boundary_at (held j) (dueAt j)) end.
Definition stopAt i := boundary_at (held i) (dueAt i).
Lemma stop_spec i : let u:=stopAt i in u<=dueAt i /\ (u<dueAt i -> held i u=false) /\ forall t,t<u -> held i t=true.
Proof.
 intro u. destruct (boundary_spec (held i) (dueAt i)) as (B & Stop & Paid). fold (stopAt i) in B,Stop. fold u in B,Stop.
 split;[exact B|]. split;[|exact Paid]. intro L. destruct Stop as [E|H];[lia|exact H].
Qed.
Hypothesis K : 4<=k.
(* The root stops at its first unpaid date C, or one date later when its visit at C is ordinary. *)
Lemma root_stop : let C:=row_turns.rootDateO o k in C<=q -> C<=stopAt 0<=S C.
Proof.
 intros C L. destruct (root_last_turn.root_date o k K) as (_ & Low & _). fold C in Low.
 pose proof (proj1 (root_last_turn.root_date o k K) : (dM (tier k 0)<priceOf 0 C)%Z) as Over. pose proof (proj1 (proj1 (row_tenth.inward o k 0 ltac:(lia)))) as V.
 destruct (stop_spec 0) as (B & Stop & Paid). change (dueAt 0) with q in B,Stop. set (u:=stopAt 0) in *. split;apply Nat.nlt_ge;intro H.
 - exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (proj1 (past _ _ V u (Stop ltac:(lia)))) (Low u H))).
 - exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Over (paid_before _ _ V u C Paid H))).
Qed.
End Table.
Local Opaque lamT kapT.
(* Every entry is paid through the date bound_age (k-3-i). *)
Lemma paid_through o k i t : i+3<=k -> t<=bound_age (k-3-i) -> (rowPrice (tier k i) (stackValue o k i) t<=dM (tier k i))%Z.
Proof.
 intros I T. exact (proj2 (proj2 (row_prefix.shorter _ _ _ t (row_tenth.inward o k i I) T))).
Qed.
(* The first unpaid date C of the root determines the dates of all rows
   above it. An entry stops after its last paid date, since the next one is
   due after its own. The upper bound of the root contracts by four from
   row to row: the last row below the contact row stops before 52. *)
Theorem calendar o k q : let C:=row_turns.rootDateO o k in 4<=k -> C<=q ->
 (forall i,i+3<=k -> cut_date.dateOK k i (stopAt o k q i)) /\
 forall i,i+4<=k -> stopAt o k q i+3<55*4^(k-4-i).
Proof.
 intros C K L.
 assert (Low:bound_age (k-3-0)<C).
 { apply Nat.nle_gt. intro H. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _
     (proj1 (root_last_turn.root_date o k K)) (paid_through o k 0 C ltac:(lia) H))). }
 pose proof (root_stop o k q K L) as Root.
 assert (Late:forall i,i+3<=k -> cut_date.dateOK k i (stopAt o k q i)).
 { unfold cut_date.dateOK. induction i as [|i IH];intro I;[exact (Nat.lt_le_trans _ _ _ Low (proj1 Root))|]. specialize (IH ltac:(lia)).
   apply Nat.nle_gt. intro H. refine (Z.lt_irrefl _ (Z.lt_le_trans _ _ _
     (proj1 (past _ _ (proj1 (proj1 (row_tenth.inward o k (S i) ltac:(lia)))) _ (proj1 (proj2 (stop_spec o k q (S i))) (Nat.le_lt_trans _ _ _ H _)))) (paid_through o k (S i) _ ltac:(lia) H))).
   change (dueAt o k q (S i)) with (thirdLength (stopAt o k q i)). unfold thirdLength.
   replace (k-3-i) with (S (k-3-S i)) in IH by lia. cbn [bound_age] in IH. apply Nat.div_le_lower_bound;lia. }
 split;[exact Late|]. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. pose proof (proj2 Root). pose proof (contact_height.p0_pow k ltac:(lia)). destruct (root_last_turn.root_date o k K) as (_ & _ & Hi & _). fold C in Hi.
   assert (E:4^k=256*4^(k-4)) by (change 256 with (4^4);rewrite <-Nat.pow_add_r;f_equal;lia).
   pose proof (Nat.pow_nonzero 4 (k-4) ltac:(lia)). pose proof (root_turn.seed_bits o). unfold pK in Hi. lia.
 - specialize (IH ltac:(lia)). replace (k-4-i) with (S (k-4-S i)) in IH by lia. rewrite Nat.pow_succ_r' in IH.
   pose proof (proj1 (stop_spec o k q (S i))) as B. change (dueAt o k q (S i)) with (thirdLength (stopAt o k q i)) in B.
   pose proof (Late i ltac:(lia)) as F. unfold cut_date.dateOK in F. pose proof (root_turn.age_floor (k-3-i)).
   unfold thirdLength in B. pose proof (Nat.Div0.mul_div_le (stopAt o k q i-9) 4). lia.
Qed.
(* The root pays its toll when it stops at its last turn. *)
Lemma root_tied o k : 4<=k -> let q:=row_turns.lastTurnO o k in stopAt o k q 0=q ->
 (token_balance.tollL (row_table.dP (tier k 0))<=rowPrice (tier k 0) (stackValue o k 0) (stopAt o k q 0))%Z.
Proof.
 intros K q E. destruct (cut_root.root_dates o k K) as (L & Tie). fold q in L,Tie. set (C:=row_turns.rootDateO o k) in *.
 destruct (root_stop o k q K L) as (A & B). fold C in A,B.
 destruct (Nat.eq_dec q C) as [D|N];[rewrite E,D;exact (Tie (eq_sym D))|].
 replace (stopAt o k q 0) with (S C) by lia.
 exact (after_unpaid _ _ (proj1 (proj1 (row_tenth.inward o k 0 ltac:(lia)))) C (proj1 (root_last_turn.root_date o k K))).
Qed.
End cut_table.
