From L3 Require lin3e20_zone lin3e267_class lin3e267_law lin3e268_profile lin3e287_level lin3e336_rows lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e419_tune lin3e41_tow lin3e9_inv.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e40_w4 lin3e41_tow lin3e267_law lin3e287_level lin3e20_zone lin3e267_class lin3e419_tune.
Import ListNotations.
From L3 Require Import lin3e336_rows lin3e38_lvl.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_scheme.rows_at lin3e390_depth.outputB lin3e227_relay.balanceAt TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e268_profile lin3e267_law lin3e9_inv.
Local Open Scope Z_scope.
Lemma third_res ka w : (3<=ka)%nat -> residues (payTable ka w 2%nat).
Proof.
 intro K. split.
 - change (Z.of_nat (Pnx (PL ka 2)) mod 4=0). unfold Pnx. lia.
 - split;[apply N2Z.is_nonneg|].
   change (forall y,y mod mZ (ka+9)=c4h ka -> y mod 4=3).
   intros y E. rewrite <- (mod_mZ_4 (ka+9) y),E. exact (c4h_m4 ka K).
Qed.
Lemma fourth_res ka w : (3<=ka)%nat -> residues (payTable ka w 3%nat).
Proof.
 intro K. split.
 - change (Z.of_nat (Pnx (PL ka 3)) mod 4=0). unfold Pnx. lia.
 - split;[apply N2Z.is_nonneg|].
   cbv delta [payTable table_at profile higher d5K descriptor dh dc lin3e267_law.residue] beta iota zeta.
   intros y E. rewrite <- (mod_mZ_4 (ka+11) y),E. rewrite mod_mZ_4. exact (cT_mod4 ka K 3).
Qed.
