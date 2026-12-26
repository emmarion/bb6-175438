From L3 Require lin3e41_fin lin3e41_tow lin3h30_ladder lin3h32_line lin3h32_rows.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lad := (@ladder true).
From L3 Require Import lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation e2 ka := (d3K ka 17 17 0).
Lemma ladder_bridge ka u rs : forall k, (k+length rs<=S u)%nat -> lad ka u k rs -> ladderG (e2 ka) (W2 ka) u k rs.
Proof.
 induction rs as [|v t IH];intros k Hk L;[exact I|].
 cbn [length] in Hk. destruct L as (M & L). split.
 - apply (proj2 (lin3h32_rows.mass_bridge ka _ v)). cbn [dlam d3K]. rewrite <-lam3_T,<-(cf_coef u k ltac:(lia)). exact M.
 - exact (IH (S k) ltac:(lia) L).
Qed.
