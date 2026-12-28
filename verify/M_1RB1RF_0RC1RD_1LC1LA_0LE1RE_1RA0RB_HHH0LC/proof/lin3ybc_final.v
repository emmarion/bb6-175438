From L3 Require Import c5_armed_to_end ex1_to_ya1_cond v06_to_x47_face xy1_to_yb7_step xz1_to_ze1_level zl4_end_to_end.
(* Each cycle starts just after contact at the end of a line.
   The first such line is level 5. No history is part of this condition. *)
From L3 Require lin3e221_loop lin3z10_open4.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String Arith Lia.
From L3 Require lin3r_rules.
Import lin3r_rules lin3ex1_levels.
Local Open Scope nat_scope.
Theorem child_step : forall k,8<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof. exact (lin3ya4_cover14.child_target). Qed.

Definition checkpoint j := lin3v11_rear.rear (2+j*4) (j*4).

Theorem cycle j c : checkpoint j c -> exists d,c -[tm]->+ d /\ checkpoint (S j) d.
Proof.
 unfold checkpoint. change (S j*4) with (4+j*4). set (i:=j*4).
 assert (lin3e221_loop.level (2+i) mod 4=2 /\
         lin3e221_loop.level (3+i) mod 4=3 /\
         lin3e221_loop.level (4+i) mod 4=0 /\
         lin3e221_loop.level (5+i) mod 4=1) as (P & F & C & L).
 { unfold lin3e221_loop.level,i. repeat split;symmetry;
     first [apply (Nat.mod_unique _ _ (1+j));lia|apply (Nat.mod_unique _ _ (2+j));lia]. }
 intro At. destruct (lin3v11_rear.enter _ _ _ At) as (p & Rp & Ep).
 destruct (lin3ze1_level.level_wide (1+i) i ltac:(unfold lin3e221_loop.level;lia)
   (or_introl P) p Ep) as (f & Rf & Ef).
 destruct (lin3ze1_level.level_wide (2+i) (1+i) ltac:(unfold lin3e221_loop.level;lia)
   (or_intror F) f Ef) as (a & Ra & Ea).
 destruct (lin3ya4_cover14.step_child (3+i) (1+i) ltac:(unfold lin3e221_loop.level;lia)
   C a Ea) as (b & Rb & Eb).
 destruct (lin3yb7_step.to_rear (5+i) ltac:(unfold lin3e221_loop.level;lia) L b Eb) as (d & Rd & Ed).
 exists d. split;[|exact Ed]. exact (progress_trans _ _ _ _ Rp (progress_trans _ _ _ _ Rf
   (progress_trans _ _ _ _ Ra (progress_trans _ _ _ _ Rb Rd)))).
Qed.
Theorem never_halts : ~halts tm c0.
Proof.
 destruct lin3c5_end.from_blank as (c & R & At).
 rewrite (halts_evstep_iff _ _ _ (progress_evstep _ _ _ R)).
 apply (progress_nonhalt tm (fun d=>exists j,checkpoint j d) c).
 - intros d [j D]. destruct (cycle j d D) as (e & Run & E).
   exists e. split;[exists (S j);exact E|exact Run].
 - exists 0. exact At.
Qed.
Theorem never_halts_text : ~halts (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string) c0.
Proof. exact never_halts. Qed.
Theorem runs_forever : forall n,exists d,multistep tm n c0 d.
Proof.
 induction n as [|n (d & R)];[eexists;constructor|].
 destruct (no_halted_step tm d) as (e & T);[intro Hd;apply never_halts;exists n,d;split;assumption|].
 exists e. replace (S n) with (n+1) by (rewrite Nat.add_1_r;reflexivity). eapply multistep_trans;[exact R|econstructor;[exact T|constructor]].
Qed.
