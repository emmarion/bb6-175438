(* The recurrence is one step from the end of each level to the end of the next, from level three
   on. Its condition describes the machine and no history. *)
From L3 Require contact_height contact_over level_child_end level_number level_three root_return start_run.
From L3 Require Import stack_tower stop_opening.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith Lia.
From L3 Require machine_rules.
Import machine_rules.
Local Open Scope nat_scope.
Notation at_level := contact_over.at_level.
(* From the end of level n+3 to the end of level n+4. Behind a child the next level is a line, and its register from the
   left end is the parent (child_end). Every other level starts in one way (next_level). Then the root makes its
   last turn and the register reads the level (over_contact). *)
Theorem next n c : at_level n c -> exists c',c -[tm]->+ c' /\ at_level (S n) c'.
Proof.
 intro At. unfold at_level in At. pose proof (Nat.div_mod_eq n 4) as Eq. pose proof (Nat.mod_upper_bound n 4 ltac:(lia)) as Lt.
 assert (Kind:stop_opening.kindOf (negb (S n mod 4 =? 1)) (n mod 4 =? 1) (level_number.level n)).
 { assert (Up:level_number.level n mod 4=n mod 4) by (replace (level_number.level n) with (n+1*4) by (unfold level_number.level;lia);apply Nat.Div0.mod_add).
   assert (Then:S n mod 4=(n mod 4+1) mod 4) by (replace (S n) with (n mod 4+1+n/4*4) by lia;apply Nat.Div0.mod_add).
   unfold stop_opening.kindOf. rewrite Then,Up. destruct (n mod 4) as [|[|[|[|r]]]];cbn;lia. }
 assert (Last:exists dst,c -[tm]->+ dst /\ stack_tower.atLast (n mod 4 =? 1) n (contact_height.tailWidth n) dst).
 { destruct (Nat.eqb_spec (n mod 4) 1) as [One|_];[|exact (contact_over.next_level n c At)].
   refine (level_child_end.child_end n c _ At). rewrite Eq,One. replace (4*(n/4)+1) with (1+2*(2*(n/4))) by lia. exact (Nat.even_add_mul_2 1 _). }
 destruct Last as (mid & Go & Last). destruct (root_return.over_contact _ _ n mid Kind Last) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Go Run) End).
Qed.
Theorem never_halts : ~halts tm c0.
Proof.
 destruct level_three.level3_end as (c & R & At).
 rewrite (halts_evstep_iff _ _ _ (evstep_trans _ _ _ _ start_run.blank_start3 (progress_evstep _ _ _ R))).
 apply (progress_nonhalt tm (fun c=>exists d,at_level d c) c).
 - intros e [d D]. destruct (next d e D) as (e' & Run & E). exists e'. split;[exists (S d);exact E|exact Run].
 - exists 0. exact At.
Qed.
