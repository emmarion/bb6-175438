(* The register that comes back crosses the contact row, by one step for every kind of level. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height frozen_contact_table level_kind level_number machine_rules margin_range opening_register reading_step
 rear_enter register_residue register_state root_free root_last_turn root_turn route_form row_after_cut row_tenth row_turns size_costs
 slot_two_words suffix_cross suffix_short tape_walk trail_broad train_step visit_contact word_older.
From L3 Require Import level_wake margin_law row_visit size_row slot_unit stack_tower stop_opening strip_visit token_balance visit_step.
Import ListNotations.
Import slot_two_words route_form List tape_walk token_balance visit_step margin_law register_state row_visit row_turns visit_slot row_after_cut
 register_residue margin_range frozen_contact_table word_older.
Local Open Scope nat_scope.
Local Opaque tollL.
(* Every kind of level crosses the contact in the same way. The head digit
   of the register is the only difference, 0 on a child and 1 otherwise. *)
(* Every contact has five saved gaps, a pair and a loose last word. *)
Local Notation head := strip_visit.head.
(* The register behind the contact row of size D, in front of the suffix. *)
Definition past c D lo hi s := exists y b r,lo+7*D+24<=y<=hi+7*D+26 /\ (1<=r)%Z /\ margin_law.margin r (p4 (PEof (Pnx D))) KE (head c) y b s.
(* A contact row is a list of objects like any row: five saved markers, a pair with its older word, and the loose last word.
   It is read from the width lo on, and the register leaves it on FE. *)
Theorem contact_list D w lo T : word_older.holdAt D w -> 3*D+4<=2*lo -> exists l,
 tapeZ D w T=tapeOf l T /\ good 0 lo l /\ cellsOf l=7*D+24 /\ wordsOf l=1 /\ forall st,fst (slot_two_words.exitOf l st)=train_step.FE.
Proof.
 set (C:=Pnx D). intros (gs & y & x & u & -> & Reg & Len & Tg & Fee & Old & Band) Lo.
 assert (L9:N.to_nat 976<=D) by exact (proj1 (proj1 Reg)). assert (L1:128<=D) by lia. assert (EC:C=4*D+8) by reflexivity.
 fold C in Band. set (g:=Z.to_N (u-token_balance.tollL C)) in *.
 assert (Wide:forall a A,64*(A+21)<=63*a -> A<=regSize 0 a).
 { intros a A Le1. unfold regSize,roomOf. clear - Le1. pose proof (Nat.div_mod_eq a 64). pose proof (Nat.mod_upper_bound a 64 ltac:(lia)). lia. }
 assert (Rg:forall a A z,64*(A+21)<=63*a -> ranged A z -> ranged (row_after_cut.regSize 0 a) z) by (intros a A z S;exact (ranged_up _ _ z (Wide a A S))).
 set (l:=marksOf (gs++[visit_step.sixGap D])++[Trn D y;Word D x;Mark (visit_step.sixGap C);Trn C g]).
 assert (Ex:forall st,fst (exitOf l st)=train_step.FE).
 { intros [fr c]. unfold exitOf,l. rewrite fold_left_app. destruct (fold_left behind (marksOf (gs++[sixGap D])) (fr,c)) as [[] c2];reflexivity. }
 exists l. unfold l. split;[unfold singleton,loose;cbn [tapeZ];rewrite tapeOf_app,tapeOf_marks;reflexivity|].
 rewrite cellsOf_app,wordsOf_app,cellsOf_marks,wordsOf_marks,length_app,Len.
 split;[|split;[cbn;unfold C,Pnx;lia|split;[reflexivity|exact Ex]]].
 assert (Read:leads 0 lo enters (fun _=>True) l).
 { apply (marks_lead 0 _ _ 2);[exact enters_valid|destruct gs;discriminate| |intro c;rewrite margin_law.endRes_snoc;exact (margin_range.six_res D)|].
   { apply Forall_app. split;[|constructor;[apply (Rg _ D);[lia|exact (trail_broad.six_bound D D (le_S _ _ (le_n _)))]|constructor]].
     refine (Forall_impl _ _ Tg). intros a A. apply (Rg _ D);[lia|exact A]. }
   rewrite length_app,Len. cbn [length].
   apply train_leads;[split;[lia|apply le_S,Wide;lia]|apply (Rg _ (2*D+3));[lia|exact Fee]|].
   destruct (old_word _ _ _ Old) as (Ry & Paid). apply word_leads;[exact L1|apply Wide;unfold Pnx;lia|exact Ry|exact Paid|].
   apply mark_leads;[apply near_valid;lia|apply (Rg _ C);[lia|exact (trail_broad.six_bound C C (le_S _ _ (le_n _)))]|]. rewrite (margin_range.six_res C:register_residue.rN (visit_step.sixGap C)=2).
   apply train_leads;[split;[lia|apply le_S,Wide;lia]|apply (Rg _ (2*C+1));[lia|exact Band]|]. apply leads_nil. exact (fun _ _=>I). }
 intros st E. split;[exact (proj1 (Read st E))|]. intro V. rewrite Ex in V. discriminate V.
Qed.
(* The one reading of a level: from the last visit of the route over all rows, a list l, and over the contact row behind them. *)
Theorem over_rows {c m w l D u lo hi R src} : let P:=pair_place.upperP (S m+2) in
 word_older.holdAt D u -> 128<=P<=D -> good P (w+1) l -> lo<=w+1+cellsOf l -> w+2+cellsOf l+wordsOf l<=hi ->
 3*D+4<=2*lo ->
 reaches c m (leavesAt c m w) (tapeOf l (tapeZ D u R)) src -> reaches c m (past c D lo hi) R src.
Proof.
 intros P Hold (P1 & PD) Fits Lo Hi Wide. apply reaches_step. intros s (fr & v & b & W & Full & M). fold P in M.
 destruct (contact_list D u lo R Hold Wide) as (k & -> & Near & Ck & Wk & Ex). rewrite <-tapeOf_app.
 assert (A:head c<=1) by (destruct c;cbn;lia).
 destruct (leads_app P (w+1) _ _ _ l k Fits (leads_more 0 P _ _ _ _ _ (Nat.le_0_l _) Lo Near) (fr,b) Full) as (F & _).
 destruct (read_list P P1 (head c) (l++k) R A v fr b s ltac:(lia) (readable_more _ _ _ (le_n _) (w+1) v _ ltac:(lia) F) M) as (o & n & e & Run & Eq & f2 & b2 & y & Ey & Y & At).
 rewrite cellsOf_app,wordsOf_app in Y. exists o,n,e. split;[exact Run|]. split;[exact Eq|].
 pose proof (Ex (exitOf l (fr,b))) as Fe. unfold exitOf in Fe,Ey. rewrite <-fold_left_app,Ey in Fe. cbn [fst] in Fe. subst f2.
 exists (1-head c+y),b2,(Z.of_nat y). split;[lia|]. split;[lia|].
 refine (margin_rate.smaller (Z.of_nat y) (p4 (regSize P y)) _ _ _ _ _ _ ltac:(lia) (register_size.compare_p4 _ _ _) At).
 unfold regSize,roomOf,PEof,Pnx. pose proof (Nat.div_mod_eq y 64). pose proof (Nat.mod_upper_bound y 64 ltac:(lia)).
 destruct Hold as (? & ? & ? & ? & _ & Reg & _). pose proof (proj1 (proj1 Reg) : N.to_nat 976<=D). lia.
Qed.
(* Behind the contact row stands the suffix that the level before has left. The register reads it, and only blanks are left. *)
Theorem over_suffix c n R src : let k:=pred (level_number.level n) in let T:=size_costs.PL k (S n) in
 suffix_cross.tailAt (contact_height.behindRow k T) R ->
 reaches c n (past c T (stop_opening.baseH k T) (13*T)) R src -> reaches c n (rear_enter.ended c n) 0inf src.
Proof.
 intros k T (kind & p & Tail & Range). apply reaches_step. intros s (y & b & r & Y & Rr & M).
 destruct (contact_height.end_facts n p y Range ltac:(fold k T;unfold stop_opening.baseH in Y;lia)) as (Room & Win).
 destruct (suffix_short.far_end_d4 r (PEof (Pnx T)) kind (head c) y b p s R Rr Room ltac:(destruct c;cbn;lia) Tail M)
   as (o & l & st & j & u & b1 & Run & E & Good & Size).
 exists o,l,st. split;[exact Run|]. split;[exact (eq_sym E)|]. destruct u as [|v];[lia|].
 exists v,j,b1,r. split;[exact (Win v Size)|]. split;[exact Rr|].
 exact (margin_rate.smaller r _ 0 _ _ _ _ _ ltac:(lia) (Z.lt_le_incl _ _ (register_size.four_pos _)) Good).
Qed.
(* From the start of a level to the last turn of its root. The widths of the far side and of both registers add, with a
   correction from 0 to 2 at either contact. *)
Theorem history n v src : contact_height.entrance n v src ->
 exists dst,src -[machine_rules.tm]->+ dst /\ stack_tower.atLast false n (contact_height.tailWidth n) dst.
Proof.
 intros (Win & j & gd & Top & Room & Start). set (k:=level_number.level n) in *. assert (K:k=n+4) by (unfold k,level_number.level;lia).
 pose proof (contact_height.window false n (S v) Win) as All. cbv beta iota zeta in All. destruct All as (Size & (Le & Big & Low) & High & (Lo & Hi) & Fits). fold k in Size,Le,Big,Low,High,Lo,Hi,Fits.
 set (e:=visit_contact.visit_contact.firstHeight k) in *. set (f:=root_row.farX k e n) in *.
 destruct (row_tenth.row_sizes k e n ltac:(clear - Size;lia)) as (Scale & _).
 refine (stack_tower.to_last false n e (v+f) _ gd _ _ src Size ltac:(fold k;lia) (le_n _) _ ltac:(intros x X;apply (Fits x);cbv zeta in X;fold k in X;lia)
   (opening_register.first_register n _ gd _ src (proj1 (Nat.add_le_mono_r _ _ 3) Le) Room Start)).
 intros g I B0 l x Money Mid Sum Hold.
 exact (root_free.cross_leaf j v (S (size_costs.PL k (2+n))) _ g I B0 l x (ltac:(unfold frozen_train.far_scale;lia):frozen_train.far_scale f v)
   (conj (proj1 Money) (Z.le_trans _ _ _ (proj2 Money) Top)) Scale Mid Sum Hold).
Qed.
(* Where level n+3 ends: the last register has read the whole tape, and only blanks are behind it. What it leaves there is the
   suffix of the next level. On a child (n mod 4 = 1) this is said of an earlier tape: the register is frozen in front of the
   rows, and it gets there when it is woken (route_form.meets). *)
Definition at_level n src := let c:=negb (n mod 4 =? 1) in meets c n (rear_enter.ended c n) 0inf src.
(* On a pinch, a fold and a line the register dies at the left end, and the level that starts there goes to the last turn of its
   root. For n = 0 the level before is level three. *)
Theorem next_level n src : meets true n (rear_enter.ended true n) 0inf src ->
 exists dst,src -[machine_rules.tm]->+ dst /\ stack_tower.atLast false n (contact_height.tailWidth n) dst.
Proof.
 intro At. destruct (rear_enter.enter n src At) as (start & Go & v & Next). destruct (history _ v start Next) as (dst & Down & Done).
 exists dst. exact (conj (progress_trans _ _ _ _ Go Down) Done).
Qed.
