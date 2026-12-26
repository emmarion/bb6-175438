From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3c3_marker lin3e86_obj.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition oid (g : nat) (o : eobj) : option (list rt * tailT) :=
  match o with
  | ODd => Some (dgt g ++ [T0; T0; T0], t011)
  | ODb => Some (dgt g ++ [T0; T1; T0], t1)
  | _ => None
  end.
Lemma oid_ident X g o Z T' l n r : oid g o = Some (Z, T') ->
  cfgR l n X (tc tE *> [S0]^^g *> ocells o *> r) = cfgR l n (X ++ Z) (tc T' *> r).
Proof.
  intro H. destruct o; try discriminate; cbn [oid] in H; inversion H; subst; unfold cfgR, CHr; rewrite !rs_app, rs_dgt; reflexivity.
Qed.
