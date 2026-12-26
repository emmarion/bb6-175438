(* lin3ybc_from18 (stage lin3ybc, by hand): THE LAST STEP, FROM THE ENTRY OF LEVEL 18.  Light: no blank join above level 17, no cover, no table.
   never_halts_from  : from an entered regular level k0 >= 9 on, a step at every level gives that the machine never halts (lin3ex1_levels.never_halts, over steps alone).
   entry18           : the entry of level 18 is reached from the blank tape (lin3w10_seventeen_run.seventeen_closed; level 14 = 18, z = 11).
   never_halts_steps : a step at every level k >= 18 is enough.
   A reduction: the hypothesis is a statement on every level; nothing here proves a level step. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith.
From L3 Require lin3w10_seventeen_run.
From L3 Require Import lin3r_rules lin3ex1_levels.
Local Open Scope nat_scope.
Theorem never_halts_from k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> stepAt k) -> ~halts tm c0.
Proof. intros K9 M R H. exact (never_halts k0 c K9 M R (fun k L=>or_intror (H k L))). Qed.
Theorem entry18 : exists c,regular 18 c.
Proof. exact lin3w10_seventeen_run.seventeen_closed. Qed.
Theorem never_halts_steps : (forall k,18<=k -> stepAt k) -> ~halts tm c0.
Proof. destruct entry18 as (c & R). exact (never_halts_from 18 c (proj1 (Nat.leb_le 9 18) eq_refl) ltac:(discriminate) R). Qed.
