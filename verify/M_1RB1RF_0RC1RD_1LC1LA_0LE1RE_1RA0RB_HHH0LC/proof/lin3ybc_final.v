(* The recurrence is one step from each level to the next, from level four
   on. Its condition describes the machine and no history. *)
From L3 Require Import e573_to_e601_four e623_to_w03_size xz1_to_ze1_level zl3_start_to_rear.
From L3 Require lin3e221_loop lin3z08_st.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith Lia.
From L3 Require lin3r_rules.
Import lin3r_rules.
Local Open Scope nat_scope.
(* at_level d c: in the machine c the contact row of level d+4 has just had
   its tenth visit. The level has d rows between its root and the contact
   row. The root and those rows have had the visits that this takes, and
   the size of the suffix behind the contact row lies in bounds fixed by d.
   The flag is true on a line (d mod 4 = 1), whose root starts one block
   later. *)
Definition at_level d c := lin3e623_top.tenth (d mod 4 =? 1) d (lin3f49_tail.tailWidth d) c.
Theorem next d c : at_level d c -> exists c',c -[tm]->+ c' /\ at_level (S d) c'.
Proof.
 unfold at_level. intro At. pose proof (Nat.div_mod_eq d 4) as Eq. pose proof (Nat.mod_upper_bound d 4 ltac:(lia)) as Lt.
 set (r:=d mod 4) in *.
 assert (Then:S d mod 4=(r+1) mod 4).
 { replace (S d) with (r+1+d/4*4) by lia. apply Nat.Div0.mod_add. }
 assert (Kind:lin3e221_loop.level d mod 4=r).
 { replace (lin3e221_loop.level d) with (d+1*4) by (unfold lin3e221_loop.level;lia). apply Nat.Div0.mod_add. }
 rewrite Then. clearbody r. destruct r as [|[|[|[|r]]]];[| | | |lia].
 - exact (lin3ya4_cover14.step_child d c Kind At).
 - exact (lin3ze1_cover.level_step true d c Kind At).
 - exact (lin3ze1_cover.level_step false d c (or_introl Kind) At).
 - exact (lin3ze1_cover.level_step false d c (or_intror Kind) At).
Qed.
Theorem never_halts : ~halts tm c0.
Proof.
 destruct lin3zl3_root.level4_ten as (c & R & At).
 rewrite (halts_evstep_iff _ _ _ (evstep_trans _ _ _ _ lin3z08_st.blank_start3 (progress_evstep _ _ _ R))).
 apply (progress_nonhalt tm (fun c=>exists d,at_level d c) c).
 - intros e [d D]. destruct (next d e D) as (e' & Run & E). exists e'. split;[exists (S d);exact E|exact Run].
 - exists 0. exact At.
Qed.
(* The same without "halts": for every n there is a configuration that the machine reaches after exactly n steps. *)
Theorem runs_forever : forall n,exists d,multistep tm n c0 d.
Proof.
 induction n as [|n (d & R)];[eexists;constructor|].
 destruct (no_halted_step tm d) as (e & T);[intro Hd;apply never_halts;exists n,d;split;assumption|].
 exists e. replace (S n) with (n+1) by (rewrite Nat.add_1_r;reflexivity). eapply multistep_trans;[exact R|econstructor;[exact T|constructor]].
Qed.
