(* The tenth visit of the contact row, and the descent from the opening through all rows up to it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height level_number machine_rules pair_start pair_three pair_turn price_register register_end register_jump register_state
 root_free root_last_turn root_row root_turn row_order row_prefix row_turns size_costs suffix_cross visit_leave visit_loose_row word_older.
From L3 Require Import pair_start child_enter merge_token root_amount row_table row_visit token_balance visit_contact visit_step.
Import row_turns row_table row_order row_prefix root_turn root_free visit_leave machine_rules row_visit suffix_cross word_older level_number
 pair_place visit_loose_row root_row child_enter visit_contact price_register visit_step register_jump register_state size_costs pair_amount.
Local Open Scope nat_scope.
(* The prices of the table of a level. Each entry sends the next its
   first call, beginning with the price before the opening of the root. *)
Notation tier := row_table.mkLd.
Fixpoint stackValue o k i :=
 match i with
 | 0=>root_amount.before o k
 | S j=>rowSend (tier k j) (stackValue o k j) 0
 end.
Local Open Scope Z_scope.
(* At the root the powers of four in the token make it even. *)
Lemma even_first b ka : (3<=ka)%nat -> (2 | root_amount.startMass b ka).
Proof.
 intro K. unfold root_amount.startMass,root_amount.before,token_balance.balanceAt. destruct b;cbn [pair_three.origin Nat.mul Nat.sub Nat.add];
  (rewrite visit_step.root_mass by (unfold pair_turn.expOK;lia));apply Z.divide_mul_r.
 - apply Z.divide_mul_r. exists (2^29). reflexivity.
 - apply Z.divide_mul_r. exists (2^33). reflexivity.
Qed.
Local Opaque rowPrice.
Local Notation U k i := (bound_age (k-3-i)).
(* What every entry of the table brings: a value that is odd and not too small, and an amount that is
   enough for all the visits before the tenth one at the top. *)
Definition funded k i r := dlo (tier k i)<=r /\ r mod 2=1 /\ covers k i (capital (tier k i) r) (U k i).
Lemma prefix k i r : (3<=k)%nat -> funded k i r -> rowPrefix (tier k i) r (U k i).
Proof.
 intros K (Low & Odd & Cov). pose proof (visit_threshold.tier_ok k i K) as D.
 split;[|split;[exact Odd|]].
 - split;[exact (conj D Low)|]. split;[|exact (row_target.tier_residue k i K)].
   apply Nat.mod_divide;[lia|]. exists (size_costs.PL k i+2)%nat. change (dP (tier k i)) with (row_visit.Pnx (size_costs.PL k i)). unfold row_visit.Pnx. lia.
 - exact (root_last_turn.covered_price k i r _ K Cov).
Qed.
Lemma even_child P i W : (2 | row_turns.childWeight P (row_table.lamT i) W).
Proof.
 do 2 apply Z.divide_mul_r. apply Z.divide_mul_l. destruct (row_target.lam_four i) as [a ->]. exists (32*a^3). ring.
Qed.
(* The first two blocks of a paid prefix determine the entire next
   clock. Both origins can always pay for the first call. *)
Theorem all_funded b k i : (i+3<=k)%nat -> funded k i (stackValue b k i).
Proof.
 intro I. assert (K:(3<=k)%nat) by lia. induction i as [|i IH].
 - split;[exact (root_last_turn.first_price b k K)|]. split;[exact (odd_opening (tier k 0) _ (row_target.tier_residue k 0 K) (even_first b k K))|].
   rewrite Nat.sub_0_r. exact (covers_root b k K).
 - specialize (IH ltac:(lia)). pose proof IH as (_ & _ & Cov). pose proof (age_floor (k-3-S i)) as A.
   assert (Age:U k i=(4*U k (S i)+12)%nat) by (replace (k-3-i)%nat with (S (k-3-S i)) by lia;reflexivity).
   assert (Origin:capital (tier k (S i)) (stackValue b k (S i))=row_turns.childWeight (dP (tier k i)) (dlam (tier k i)) (capital (tier k i) (stackValue b k i)))
    by exact (slot_edge.start_mass _ _ (row_prefix.shorter _ _ _ 11 (prefix k i _ K IH) ltac:(lia))).
   rewrite Age in Cov. unfold funded.
   split;[exact (sent_floor _ _ (row_prefix.shorter _ _ _ 11 (prefix k i _ K IH) ltac:(lia)) (visit_threshold.kap_all k i K))|]. rewrite Origin.
   split;[apply (odd_opening (tier k (S i)) _ (row_target.tier_residue k (S i) K));rewrite Origin;exact (even_child _ i _)|exact (root_last_turn.child_covers k i _ _ Cov)].
Qed.
Corollary inward b k i : (i+3<=k)%nat -> rowPrefix (tier k i) (stackValue b k i) (U k i).
Proof. intro I. exact (prefix k i _ ltac:(lia) (all_funded b k i I)). Qed.
Local Transparent rowPrice.
Local Open Scope nat_scope.
Import visit_step.
Local Open Scope nat_scope.
Import root_free.
Local Open Scope nat_scope.
(* The far side answers a register of size q. First holds of the size p of the
   suffix that its first answer leaves. The second one adds q. *)
Lemma leaf_answers Stop (Tail Band:nat->Prop) R :
 (forall l src,Stop l R src -> leaves Tail Band l src) -> answers (Deal Stop Band (tailAt Tail)) R.
Proof.
 intros Leaf l c Hold. destruct (Leaf l c Hold) as (s & p & v & Fits & Good & Run).
 exists (suffix s p),v. exact (conj (conj Good (ex_intro _ s (ex_intro _ p (conj eq_refl Fits)))) (progress_evstep _ _ _ Run)).
Qed.
Definition lastTail (First:nat->Prop) q w := exists p,First p /\ p+q+1<=w<=p+q+1+2.
Lemma last_answers (First:nat->Prop) q R : (forall p,First p -> visit_contact.separation q p) -> tailAt First R ->
 answers (Deal (turnStop q) (fun v=>exists p,First p /\ about (p+q+1) v) (tailAt (lastTail First q))) R.
Proof.
 intros Guard (s & p & Rear & Fits). apply leaf_answers. intros l src (I & B & Mid & Mass & Hold). rewrite <-Rear in Hold.
 destruct (direct_leaf s p _ _ _ _ _ (Guard p Fits) Mid Mass Hold) as (s' & w & v & Join & Good & Go).
 exists s',w,v. split;[exists p;exact (conj Fits Join)|]. split;[exists p;exact (conj Fits Good)|exact Go].
Qed.
(* THE FIRST CALL OF A ROW. At an even date a the slot holds a fee W and no word yet. The second visit from there sends the
   register over the end of the row, and what stands behind answers it. The amount that comes back pays for four more visits,
   and they put a seed in front of the next row. *)
Theorem first_call d r U a W B M T (Pays:nat->Prop) Leaves c :
 let P:=dP d in let q:=S (Pnx P) in
 rowPrefix d r U -> a+6<=U -> a mod 2=0 -> roomy P (sixGap P,Some W,None) -> (2*Z.of_N W<=p4 q)%Z ->
 visits P (rowIn d r) M B -> a+7<=M -> (forall Q D,answers D Q -> forall z,issue P (rowIn d r) D B Q (a+2) z) ->
 answers (Deal (turnStop q) Pays Leaves) T -> (forall v,Pays v -> (64*p4 q<=Z.of_nat (v+2))%Z) ->
 B (tapeZ P (rowAt d r a (sixGap P,Some W,None) []) T) a c ->
 exists T' v u dst,Pays v /\ Leaves T' /\ seeds (Pnx P) v u /\ c -[tm]->+ dst /\
  B (tapeZ P (rowAt d r (a+7) (keptAt d r (a+3),None,None) (singleton (Pnx P) u)) T') (a+7) dst.
Proof.
 intros P q Paid HU Even Full Top Flat HM Pay Ans Large Start. pose proof (fun u H=>row_prefix.ordinary_paid d r U u Paid H) as F.
 pose proof (root_last_turn.plain_size _ _ (proj1 Paid)) as Reg. pose proof (shorter _ _ _ a Paid ltac:(lia)) as X. pose proof (proj1 (price_cap _ _ _ X)) as X0.
 assert (Room:let g:=merge_fee.thirdGap P (row_ascent.wordGap P W (rowPrice d r a)) in (22*Z.of_nat (Pnx P)+52<=g /\ 2*g<p4 q)%Z).
 { split;[exact (word_room P W _ Reg Full (visit_slot.paid_calls d _ (proj2 (proj2 X))))|]. pose proof (merge_floor P _ Reg X0). pose proof (four_pos (P+P)). pose proof (four_pos q).
   pose proof (child_cost.parentFee_nonneg (2*P+3)). unfold merge_fee.thirdGap,row_ascent.wordGap. lia. }
 assert (A2:(a+2) mod 2=0) by (replace (a+2) with (a+1*2) by lia;rewrite Nat.Div0.mod_add;exact Even).
 destruct (slot_edge.row_run d r a 2 (sixGap P,Some W,None) [] (fun u I=>F u ltac:(lia)) Full) as (Path & _ & Fee);
  [unfold onDate;cbn [visit_slot.phaseR];rewrite <-Nat.Div0.add_mod_idemp_l,Even;reflexivity|exact (le_n _)|].
 destruct (run_climb Flat Path Start ltac:(lia)) as (c1 & Move & Ready).
 pose proof (rect_pair _ _ _ Paid a ltac:(lia)) as Hit. replace (S (S a)) with (a+2) in Hit by lia.
 destruct (Pay T _ Ans _ _ c1 (slot_edge.row_exit d r (a+2) _ _ A2 (shorter _ _ _ (a+2) Paid ltac:(lia)) Fee Hit Room) Ready) as (T' & v & c2 & (Value & Tail) & Run & Back).
 destruct (birth _ _ _ Paid (a+2) v A2 ltac:(lia) (Large v Value)) as (u & Seed & Plan).
 destruct (run_climb Flat Plan Back ltac:(lia)) as (dst & Lift & Free).
 replace (S (a+2)+4) with (a+7) in Free by lia. replace (S (a+2)) with (a+3) in Free by lia.
 exists T',v,u,dst. split;[exact Value|]. split;[exact Tail|]. split;[exact Seed|]. split;[|exact Free].
 exact (evstep_progress_trans _ _ _ _ Move (progress_evstep_trans _ _ _ _ Run Lift)).
Qed.
(* The size s of the far side and of the register that crosses it, against the size W of the contact row. Its two
   bounds are all that the descent asks of the far side. *)
Lemma guard W s p : 7<=W -> 2*W+7<=s /\ s+7<=Pnx W -> s<=p<=s+2 -> visit_contact.separation (S (Pnx W)) p.
Proof. intros Low Wide L. unfold visit_contact.separation. unfold Pnx in *. lia. Qed.
(* The seed of the contact row, when the far side and the register together have the size s. *)
Lemma large_seed W s v : 2*W+7<=s /\ s+7<=Pnx W -> suffix_cross.about s v -> (64*p4 (S W)<=Z.of_nat (v+2))%Z /\ forall u,row_order.seeds W v u -> largeEntry W u.
Proof.
 intros (L & H) (V1 & V2).
 pose proof (register_size.compare_p4 (7+(W+W)) s ltac:(lia)) as L1. pose proof (register_size.compare_p4 (7+s) (Pnx W) ltac:(lia)) as L2. pose proof (register_size.compare_p4 W (W+W) ltac:(lia)) as L3.
 rewrite p4plus in L1,L2. change (p4 7) with 16384%Z in L1,L2. pose proof (four_pos W). rewrite fourS. split;[lia|]. intros u (_ & U). rewrite fourS in U. unfold largeEntry. lia.
Qed.
(* The contact row makes this call at date two. With its visit nine it is complete: the tape X before that visit turns into the list w. *)
Theorem ten_base d r U u (First:nat->Prop) R (B:visitState) c :
 let P:=dP d in let q:=S (Pnx P) in
 rowPrefix d r U -> 9<=U -> largeEntry P u ->
 (forall p,First p -> visit_contact.separation q p) -> tailAt First R ->
 visits P (rowIn d r) 9 B -> (forall Q D,answers D Q -> forall z,issue P (rowIn d r) D B Q 2 z) ->
 B (tapeZ P (singleton P u) R) 0 c ->
 exists T dst X w,tailAt (lastTail First q) T /\ c -[tm]->+ dst /\ B X 9 dst /\ turnsTo P (rowIn d r 9) X (tapeZ P w T) /\ holdAt P w.
Proof.
 intros P q Paid H (Low & Top) Guard Tail Flat Pay Init. pose proof (root_last_turn.plain_size _ _ (proj1 Paid)) as Reg.
 pose proof (proj2 (costs_positive P (proj1 Reg))) as Toll. assert (Small:(2*Z.of_N (Z.to_N (u-tollL P))<=p4 q)%Z) by (pose proof (four_pos (P+P));unfold q;rewrite fourS;lia).
 destruct (first_call d r U 0 _ B 9 R _ _ c Paid ltac:(lia) eq_refl (loose_roomy P u Reg Low) Small Flat ltac:(lia) Pay (last_answers First q R Guard Tail)) as (T & v & u1 & mid & (p & Fits & Value) & Left & Seed & Run & Done);[|exact Init|].
 - intros v (p & Fits & V1 & _). change (64*p4 q<=Z.of_nat (v+2))%Z. destruct (Guard p Fits) as (L & _). rewrite Nat.add_1_r,fourS in V1.
   pose proof (register_size.compare_p4 (3+q) (p+q) ltac:(lia)) as V3. rewrite p4plus in V3. change (p4 3) with 64%Z in V3. lia.
 - destruct (Guard p Fits) as (L & High & _). destruct (contact_plan d r U p v u1 Paid H L High Value Seed) as (w & (v7 & Up7 & v8 & Up8 & v9 & Up9 & <-) & Held).
   destruct (run_climb (q:=2) Flat (ex_intro _ v7 (conj Up7 (ex_intro _ v8 (conj Up8 eq_refl)))) Done (le_n _)) as (dst & Move & End).
   exists T,dst,(tapeZ P v8 T),v9. split;[exact Left|]. split;[exact (progress_evstep_trans _ _ _ _ Run Move)|exact (conj End (conj (Up9 T) Held))].
Qed.
(* All that the rows learn about the far side: a register of size q that
   crosses it with a gap between 4^(h+3) and top leaves the common result
   for the size s (suffix_cross.crosses). *)
Definition farPays o r q h top s := forall g I B l src,
 (register_end.power h<=Z.of_nat g<=Z.of_nat top)%Z -> pair_start.middle q I -> (Z.of_nat B<=8*register_size.p4 q)%Z ->
 merge_token.holding (pair_start.firstOdd q I) B l (root_turn.behind o r true h g) src -> suffix_cross.crosses s l src.

(* The opening height e and the level fix every height up to
   the contact: t at the last register of row i, h after its turn. *)
Lemma row_sizes k e i : let C:=Pnx (upperP k) in e+i+8<=C /\ C+8<=2*e ->
 let P:=size_costs.PL k (2+i) in let t:=farE k e i in let h:=sizeD (S P) (t-2) in
 scales3 (S P) (t-2) /\ spacing P h /\ P+6<=h /\ dbHeight P h=farE k e (S i) /\ h<=farE k e (S i).
Proof.
 intros C B P t h. destruct (farE_balance k e i ltac:(lia)) as (_ & T & _ & N).
 pose proof (row_floor k i) as LP. fold C in T,LP. fold P in T,N,LP. clearbody C P. unfold h.
 unfold spacing,scales3,dbHeight,pair_start.endHeight,sizeD,child_height.z3,PEof in *;repeat split;lia.
Qed.

Section Rows.
Variable n:nat.
Local Notation k := (level n).
Local Notation C := (Pnx (upperP k)).
Local Notation D := (row_table.mkLd k).
Lemma Level : k=n+4.
Proof. unfold level. lia. Qed.
Variable e:nat.
Local Notation E := (farE k e n).
Hypothesis Size : e+n+8<=C /\ C+10<=2*e.
Lemma heights i : i<=n -> farE k e i<=E.
Proof.
 intro I. pose proof Level. replace (farE k e n) with (farE k e (n-i+i)) by (f_equal;lia). generalize (n-i). intro a.
 induction a as [|a IH];[apply le_n|]. cbn [Nat.add].
 pose proof (proj2 (proj2 (proj2 (farE_balance k e (a+i) ltac:(lia))))). lia.
Qed.
End Rows.
Local Open Scope Z_scope.
Lemma toll_form n : RegSz n -> 3*tollL n=32*p4 n-9*Z.of_nat n-20.
Proof.
 intro R. pose proof (size_costs.UK_R n R) as U. pose proof (register_size.L_A n) as A.
 revert U A. generalize (tollL n) (Z.of_N (LpN n)) (p4 n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*p4 n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (size_costs.AP_R n R). pose proof (register_size.L_A n) as A.
 revert A. generalize (Z.of_N (LpN n)) (p4 n). intros. lia.
Qed.
