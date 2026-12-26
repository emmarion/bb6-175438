(* lin3ybc_final (stage lin3ybc, by hand): THE MACHINE 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC DOES NOT HALT FROM THE BLANK TAPE.
   Level 18 is entered from the blank tape (lin3ybc_from18.entry18), and every level k >= 18 makes its step:
   child_step           : k = 0 mod 4, lin3ya4_cover14.child_target with lin3ze2_short.short_target;
   line                 : k = 1 mod 4, lin3yb7_step.line_step;
   pinch and fold       : k = 2, 3 mod 4, lin3ze1_level.reg_step10.
   never_halts          : ~halts tm c0, no premise.  What tm, c0 and halts are: lin3ybc_check.
   never_halts_text     : the same with the machine written as text.   runs_forever : after every number n of steps the machine is in some configuration.
   never_halts_routes, never_halts_routes18, never_halts_line : the same with all routes, child and line, or the line alone as hypotheses. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String Arith Lia.
From L3 Require lin3ze1_level lin3ya4_cover14 lin3ze2_short lin3yb7_step.
From L3 Require Import lin3r_rules lin3ex1_levels lin3ybc_from18.
Local Open Scope nat_scope.
Lemma nine_of k : 18<=k -> 9<=k. Proof. lia. Qed.
Theorem never_halts_routes : (forall k,18<=k -> k mod 4=0 -> stepAt k) -> (forall k,18<=k -> k mod 4=1 -> stepAt k) ->
 (forall k,18<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k) -> ~halts tm c0.
Proof.
 intros Kid Line Reg. apply never_halts_steps. intros k L. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 assert (C:k mod 4=0 \/ k mod 4=1 \/ (k mod 4=2 \/ k mod 4=3)) by (clear - B;lia).
 destruct C as [M|[M|M]];[exact (Kid k L M)|exact (Line k L M)|exact (Reg k L M)].
Qed.
Theorem never_halts_routes18 : (forall k,18<=k -> k mod 4=0 -> stepAt k) -> (forall k,18<=k -> k mod 4=1 -> stepAt k) -> ~halts tm c0.
Proof. intros Kid Line. exact (never_halts_routes Kid Line (fun k L=>lin3ze1_level.reg_step10 k (nine_of k L))). Qed.
Theorem child_step : forall k,9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof. exact (lin3ya4_cover14.child_target lin3ze2_short.short_target). Qed.
Theorem never_halts_line : (forall k,18<=k -> k mod 4=1 -> stepAt k) -> ~halts tm c0.
Proof. exact (never_halts_routes18 (fun k L=>child_step k (nine_of k L))). Qed.
Theorem never_halts : ~halts tm c0.
Proof. exact (never_halts_line (fun k L=>lin3yb7_step.line_step k (nine_of k L))). Qed.
Theorem never_halts_text : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string) c0.
Proof. exact never_halts. Qed.
Theorem runs_forever : forall n,exists d,multistep tm n c0 d.
Proof.
 induction n as [|n (d & R)];[eexists;constructor|].
 destruct (no_halted_step tm d) as (e & T);[intro Hd;apply never_halts;exists n,d;split;assumption|].
 exists e. replace (S n) with (n+1) by (rewrite Nat.add_1_r;reflexivity). eapply multistep_trans;[exact R|econstructor;[exact T|constructor]].
Qed.
