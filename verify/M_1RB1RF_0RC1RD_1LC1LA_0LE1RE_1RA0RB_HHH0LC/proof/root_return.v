(* The register that comes back reads the root as an ordinary row and reaches the contact row. *)
(* The root's return, and the step of a level that is built on it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height contact_over level_number root_row route_form route_room row_read_back row_turns size_costs size_level slot_two_words
 stop_last.
From L3 Require Import cut_table row_table row_visit stack_tower stop_opening token_balance.
Import row_visit row_table level_number pair_place row_turns stop_opening route_form slot_two_words.
Local Open Scope nat_scope.
(* The root returns as an ordinary row.
   Its stop C is a date of the row root k over `root_amount.before o k`, with the
   ordinary marker C/2. This row is the entry 0 of the table of the level,
   and stack_tower.to_deadline decides its turn at C as for every entry: a
   price at the toll keeps the slot, any other price leaves a readable slot.
   The stops read the same row, at its last turn. Nothing depends on the origin o or on whether
   the slot was kept or replaced. *)
(* From the last turn of the root over the contact row. The root is
   the entry 0 of the table and its last turn q is its deadline, where
   the induction over the rows ends (stack_tower.life). The root takes the turn q from the
   free row, and the route reads the register out of it. The register crosses the root, the n rows and the
   contact row. The root and the rows spend at most their allowance of
   P+4 cells a date (stack_tower.left_list). This holds for every kind of level, and at level four, where n is
   zero. *)
Theorem over_contact c o n src : let k:=level n in kindOf c o k ->
 stack_tower.atLast o n (contact_height.tailWidth n) src -> reaches c (S n) (rear_enter.ended c (S n)) 0inf src.
Proof.
 intro k. set (T:=size_costs.PL k (2+n)). intros Kind (R & u & b & Tl & Hold & Behind & z & l & Here & More & End). destruct (route_of c o n Kind) as [RT]. destruct (stop_last.last_visit o n) as (Fee & Pass). fold k in Fee,Pass.
 destruct (route_room.route_room o n RT) as (Lo & Least & Most). fold k in Lo,Least,Most.
 set (P:=upperP k) in *. set (q:=row_turns.lastTurnO o k) in *. set (C:=cut_table.stopAt o k q 0) in *. set (w:=widthAt RT q) in *. fold T in Lo,Least,Most. set (H:=stop_opening.baseH k T) in *.
 assert (E:k=n+4) by (unfold k,level;lia).
 assert (K:4<=k) by lia. assert (K3:3<=k) by exact (Nat.lt_le_incl _ _ K). set (d:=root k) in *. set (r:=root_amount.before o k) in *.
 (* the table of the level *)
 destruct (cut_root.root_dates o k K) as (Late0 & _). fold q in Late0.
 pose proof (cut_table.root_tied o k K) as Tie. fold q C in Tie. pose proof (proj1 (cut_table.stop_spec o k q 0) : C<=q) as Late.
 assert (P512:N.to_nat 512<=P) by (pose proof (proj1 (proj1 (size_row.size_row.regA_PL k 1 ltac:(lia))) : N.to_nat 976<=P);lia). assert (P128:128<=P) by lia.
 fold k in Here,More,End. fold q in Here,More,End. change (cut_table.dueAt o k q 0) with q in Here,More,End. fold C in Here,More,End.
 specialize (More ltac:(destruct (Nat.eq_dec C q) as [E0|N0];[right;exact (Tie E0)|left;lia])).
 (* its last turn, and what the register reads there *)
 pose proof (stack_tower.entry o n q Late0 0 ltac:(lia)) as Fa. fold k in Fa. fold C in Fa.
 pose proof (stack_rows.row_stands _ _ _ _ _ Fa) as St. pose proof (stack_rows.s_date _ _ _ St) as C13.
 destruct (row_read_back.next_turn d r C _ (stack_rows.s_plain _ _ _ St) (stack_tower.settled_at k 0 _ _ _ ltac:(lia) Fa C (le_n _)) ltac:(lia) P512 q z l Late Here More) as (Row1 & _ & Turn).
 pose proof (Turn (tapeOf b (tapeZ T u R))) as Act.
 change (rowIn d r q) with (rowIn (root k) (root_amount.before o k) q) in Act. rewrite (root_row.clock o k K3) in Act.
 destruct (root_turn.shift_first o (S n) _ q src _ End Act) as (site & Go & Sh).
 pose proof (contact_height.lift_price k n) as Top. fold P T in Top.
 pose proof (contact_height.lift_le n (Pnx P)) as Rise. rewrite Top in Rise.
 assert (Up2:3*T+2*P+8<=2*H).
 { pose proof (contact_height.row_prices k (2+n) ltac:(lia) ltac:(lia)) as (_ & Bt & _). fold T in Bt. unfold H,stop_opening.baseH,P,upperP,Pnx,size_level.PK. clear - Bt. lia. }
 pose proof (Nat.Div0.mul_div_le P 8) as P8. pose proof (Nat.Div0.mul_div_le T 8) as T8.
 replace q with (S q-1) in Fee by (rewrite Nat.sub_succ;apply Nat.sub_0_r).
 (* the root's row, and behind it the rows of the table: one list *)
 destruct (stack_tower.left_list o n q Late0 0 _ _ b (S q) (w+1) ltac:(lia) Row1 (le_S _ _ Late) Fee Behind) as (Row & Low & High).
 { change (Pnx P+P/8+1<=w+1). clear - Lo Rise P8. lia. }
 { change (T+T/8+1<=w+1+((S q-C)*(P+3)+C/2)). clear - Least Up2 T8 P128. destruct (C mod 4=?1);lia. }
 match type of Row with good _ _ ?l => set (L:=l) in * end.
 change ((S q-C)*(P+3)+C/2+(if C mod 4=?1 then 0 else P+3)<=cellsOf L) in Low. change (cellsOf L+wordsOf L+10*(T+4)<=S q*(P+4)) in High.
 apply (contact_over.over_suffix c (S n) R src Tl).
 refine (reaches_after _ _ _ _ _ _ (progress_evstep _ _ _ Go) _).
 refine (contact_over.over_rows (w:=w) (l:=L) (D:=T) (lo:=H) (hi:=13*T) Hold _ _ _ _ _ _).
 - change (128<=P<=T). clear - P128 Rise. unfold Pnx in Rise. lia.
 - exact (leads_more 0 P _ _ _ _ _ (Nat.le_0_l _) (le_n _) Row).
 - clear - Least Low. lia.
 - clear - Most High. lia.
 - clear - Up2. lia.
 - unfold L. rewrite (tapeOf_app _ b),(tapeOf_app (marksOf _)),tapeOf_marks. exact (Pass c RT _ site Sh).
Qed.
