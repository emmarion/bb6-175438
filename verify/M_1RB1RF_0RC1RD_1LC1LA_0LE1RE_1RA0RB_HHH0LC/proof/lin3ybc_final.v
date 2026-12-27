From L3 Require Import ex1_to_ya1_cond xy9_to_yb7_step xz1_to_zf0_level ya4_to_ya4_cover14 ya4_to_ze2_short z01_to_z01_entry8_run.
(* The machine 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC does not halt from the blank tape.
   entry8      : level 8 is entered from the blank tape (lin3z01_entry8_run.blank_eight_entry).
   level_step  : every level k >= 8 makes its step (lin3ex1_levels.stepAt); 8 is a child level:
     child_step       : k = 0 mod 4, lin3ya4_cover14.child_target with lin3ze2_short.short_target;
     line             : k = 1 mod 4, lin3yb7_step.line_step;
     pinch and fold   : k = 2, 3 mod 4, lin3ze1_level.reg_step10.
   never_halts : ~halts tm c0, no premise.  What tm, c0 and halts are: lin3ybc_check.
   never_halts_text : the same with the machine written as text.   runs_forever : after every number n of steps the machine is in some configuration. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String Arith Lia.
From L3 Require lin3r_rules.
Import lin3r_rules lin3ex1_levels.
Local Open Scope nat_scope.
Theorem entry8 : exists c,regular 8 c.
Proof. exact lin3z01_entry8_run.blank_eight_entry. Qed.
Theorem child_step : forall k,8<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof. exact (lin3ya4_cover14.child_target lin3ze2_short.short_target). Qed.
Theorem level_step : forall k,8<=k -> stepAt k.
Proof.
 intros k L. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 assert (C:k mod 4=0 \/ k mod 4=1 \/ (k mod 4=2 \/ k mod 4=3)) by (clear - B;lia).
 destruct C as [M|M];[exact (child_step k L M)|]. assert (L9:9<=k) by (destruct (Nat.eq_dec k 8) as [->|Ne];[destruct M as [M|[M|M]];discriminate M|clear -L Ne;lia]).
 destruct M as [M|M];[exact (lin3yb7_step.line_step k L9 M)|exact (lin3ze1_level.reg_step10 k L9 M)].
Qed.
Theorem never_halts : ~halts tm c0.
Proof.
 destruct entry8 as (c & R). apply (lin3ex1_levels.never_halts 8 c);[lia|discriminate|exact R|].
 intros k L. apply level_step. lia.
Qed.
Theorem never_halts_text : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string) c0.
Proof. exact never_halts. Qed.
Theorem runs_forever : forall n,exists d,multistep tm n c0 d.
Proof.
 induction n as [|n (d & R)];[eexists;constructor|].
 destruct (no_halted_step tm d) as (e & T);[intro Hd;apply never_halts;exists n,d;split;assumption|].
 exists e. replace (S n) with (n+1) by (rewrite Nat.add_1_r;reflexivity). eapply multistep_trans;[exact R|econstructor;[exact T|constructor]].
Qed.
