From BusyCoq Require Individual62 TM.
From L3 Require lin3e329_single lin3e358_buffer lin3e358_entry lin3e35_kap lin3e395_entry lin3e406_entry lin3e406_via lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e358_buffer lin3e358_entry lin3e395_entry lin3e329_single lin3e406_via.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e197_guard.minGap lin3e91_chain.thrD room_after six_entry.
From L3 Require Import lin3e406_entry.
Theorem tagged_entry :
 exists gd, c0 -[tm]->+ six_entry gd /\ room_after 2 gd (3*reserve6) /\
 Z.of_nat gd<=ceiling6 /\ Z.of_nat gd mod 4=offset6.
Proof.
 destruct blank_tagged as (c & total & Run & Form & [Cost Cap] & Input & Value).
 destruct (enter_regular 2 (N.to_nat 16411559) c (3*reserve6)
    (nonnegative_scale (N.to_nat 16411559-16)) Form (Z.le_trans _ _ _ price_credit Cost)) as (gd & A & Eq & R).
 exists gd. split;[exact (progress_trans _ _ _ _ Run A)|]. split;[exact R|].
 split.
 2: { rewrite Eq,Value. exact (offset_mod 2 actualFb (N.to_nat 16411559) total Input). }
 refine (bounded_death 2 _ c gd _ _ Eq Cap).
 - clear. lia.
 - clear. assert (W:Z.of_nat (P0K (S (S 2)+2))=31399) by (vm_compute;reflexivity).
   apply Nat2Z.inj_le. rewrite W. lia.
Qed.
