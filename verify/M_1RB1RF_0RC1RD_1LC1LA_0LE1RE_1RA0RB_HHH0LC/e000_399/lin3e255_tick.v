From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e41_inv lin3e40_lvg lin3e38_fin.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e38_k2.
Local Open Scope nat_scope.
Definition root ka a b c :=
 d2T ka (ka+5) (c2K ka) (kap2K ka) (lo2K ka) (M2K ka) false (ka+5) (D02K ka) a b c.
Definition tick ds r ss ss' :=
 upT closedTop ds 0%Z r ss []=Some (0%N,ss',[]).
Lemma token_independent d ds r s t ss' X :
 tick (d::ds) r (s::t) ss' ->
 upT closedTop (d::ds) (Z.of_N X) r (s::t) []=Some (X,ss',[]).
Proof.
 unfold tick. destruct s as [[[rs G] [a|]] [b|]];cbn [upT];unfold upSd,upSP,upSF;cbv zeta.
 - match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
     let ty:=type of car in unify ty (option (list Z * Z * Z));
     destruct car as [[[rs1 x] r1]|] end;[|discriminate].
   destruct (upT closedTop ds x r1 t []) as [[[u t'] zz]|];[|discriminate].
   destruct (_ && _)%bool;intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
 - destruct (capSb _ _ _ _ _);intro E;inversion E;subst;rewrite N2Z.id;reflexivity.
Qed.
Lemma root_ok ka a b c : 3<=ka -> LvD (root ka a b c).
Proof. intro K. exact (LvK_LvG _ _ _ _ _ _ _ _ _ _ (lvk2_K ka K)). Qed.
