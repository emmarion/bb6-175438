From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_sim lin3s14_ltape lin3e46_kern.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3s18_vdesc.
Unset Lia Cache.
Unset Nia Cache.
Definition moveW (vmin : nat) (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match vdescSP vmin x with
  | Some r => Some (341%nat, r)
  | None => moveL26K lim x
  end.
Theorem moveW_sound vmin lim x j y k : moveW vmin lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  unfold moveW. destruct (vdescSP vmin x) as [[y1 k1]|] eqn:E.
  - intro H. injection H as _ <- <-. exact (vdescSP_sound _ _ _ _ E).
  - apply moveL26K_sound.
Qed.
