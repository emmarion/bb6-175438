(* A register that has read the whole tape dies at the left end, and the next level starts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height level_kind level_price register_end strip_visit.
From L3 Require Import counter_pass margin_law visit_contact.
Import ListNotations.
Import machine_rules level_number rear_forms turn_paid visit_contact frozen_train register_state raw_register.
Local Open Scope nat_scope.
(* Level m+4 has m rows above its root. *)
(* The register behind the suffix runs onto the blank tape. It stops there, or it dies and leaves a train.
   The head then walks to the left end and back. Either way the word that is left begins with the
   same six-cell marker, and the last sweep spends at most six cells beyond its linear cost. *)
Lemma terminal m W G t k Hd v I : let s:=(k,Hd,S (S v),I) in
 let T:=span s W G t in
 let V:=(I+Z.of_nat (length Hd)*p4 (S (S (S v))))%Z in
 62<=v -> length Hd=register_end.exitHead 1 k ->
 (8*Z.of_nat (S (S v))+4<=V)%Z ->
 Rep s W G ->
 exists a,
   counted m s W G t 0inf -[tm]->+ walk_left_end.Barr0
     (counter_word.retS (level_death.pinchK m) ([S0]^^(N.to_nat a) *> right_at k v)) /\
   (Z.of_nat T+V-4*Z.of_nat (S (S v))-6<=Z.of_N a<=Z.of_nat T+V)%Z.
Proof.
 intros s T V U Len Cost Rep0. unfold T,V,span. set (K:=level_death.pinchK m).
 assert (End:register_end.endOK (k,Hd,S (S v),I)) by exact (conj (le_n_S _ _ (le_n_S _ _ (Nat.le_0_l v))) Cost).
 destruct (register_end.blank_end s _ 0 _ (reading_step.StepOKL_id s) End W G Rep0 (register_view.pile K) t) as (g & Path & EX).
 subst s. cbn [register_end.endTail register_end.endGap] in Path,EX. replace (S (S v)-2) with v in Path by lia. rewrite Len in Path.
 exists (N.of_nat g). rewrite Nat2N.id. split;[|destruct k;cbn [register_cells.tofs] in EX;lia].
 exact (progress_trans _ _ _ _ Path (walk_left_end.leftend_ret_frame K _)).
Qed.

(* A level has ended: the register has read the whole tape, its size S v is in the window of the level, and it has a margin.
   Its head digit as KE is 0 on a child (c = false) and 1 otherwise. *)
Definition ended (c:bool) n s := exists v k b r,
 contact_height.endWin n v /\ (1<=r)%Z /\ margin_law.margin r 0 k (register_end.exitHead (strip_visit.strip_visit.head c) k) (S v) b s.
(* With a head digit it dies at the left end, and the next level starts on what it leaves. *)
Theorem enter m c : level_kind.metS m (ended true m) 0inf c -> exists d,c -[tm]->+ d /\ exists v,contact_height.entrance m v d.
Proof.
 intros (s & W & G & t & (v & j & b & r & Win & Rr & Good) & A & -> & Mt).
 pose proof (contact_height.window false m v Win) as All. cbv beta iota zeta in All. destruct All as (_ & (_ & Big & Low0) & (High & _) & _).
 set (k:=level m) in *. set (h:=root_row.farE k (firstHeight k) m) in *. set (e:=root_row.farX k (firstHeight k) m) in *.
 pose proof (level_price.meter_limit m e ltac:(fold k;lia)) as Cap. destruct v as [|v];[lia|].
 destruct (paid_exit r 0 j _ (S (S v)) b s Rr (Z.le_refl _) ltac:(lia) Good) as (Hd & I & -> & Head & Cost & Paid).
 rewrite <-Head in Paid,Cost.
 pose proof (four_pos (S (S v))) as Pos. pose proof (register_size.four_pos (S (S v)-16)) as Pos2.
 assert (Low:(-4*p4 (S (S v))<=I)%Z) by (rewrite fourS in Paid;destruct (length Hd) as [|[|]];[lia|lia|destruct j;discriminate Head]).
 pose proof (level_kind.meter_span e _ _ _ (S (S v)) _ _ _ _ ltac:(lia) Cap Low A Mt) as Span.
 destruct (terminal m W G t j Hd v I ltac:(lia) Head Cost A) as (x & Step & Price).
 pose proof (level_price.credit_limit m) as Pay. fold k in Pay.
 pose proof (register_size.compare_p4 (2*size_level.P0K k+12) (S (S v)-16) ltac:(lia)) as Pay1.
 pose proof (register_size.compare_p4 (h+3) (S (S v)-16) ltac:(lia)) as Fuel.
 destruct (paid_death m x _ (3*p4 (h+3))%Z (root_turn.right_marker j v) ltac:(pose proof (register_size.four_pos (h+3));lia) ltac:(lia))
   as (gd & Go & Eg & Rm).
 pose proof (register_size.compare_p4 (S (S (S v))) (e-5) ltac:(lia)) as Rise.
 assert (Up:(Z.of_nat gd<=p4 (e-3))%Z) by (replace (e-3) with (S (S (e-5))) by lia;rewrite !(fourS (S _)),!(fourS (e-5));lia).
 eexists. split;[exact (progress_trans _ _ _ _ Step Go)|].
 exists v. split;[exact Win|]. exists j,gd. exact (conj Up (conj Rm eq_refl)).
Qed.
