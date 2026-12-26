From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e115_entry lin3e92_crossz lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e35_wok lin3e493_head lin3e493_window lin3e492_prices.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_data ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> (2*j+5<=i<=12*ka)%nat ->
 KR (PK ka)+6-3*remT ka i j=tokJ ka i j /\
 RangeZ (PK ka) (remT ka i j) /\ capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i j) by (unfold expOK;lia).
 destruct (linear_price ka i j K J (proj2 I) E) as [C B].
 pose proof (tok_div3 ka H i j J E). split;[lia|].
 exact (conj (remT_range ka H i j J E C) (conj C B)).
Qed.
Lemma enough_exponent ka i j : (2<=j)%nat -> (ka+4*j<2*i)%nat -> valOKh ka i j.
Proof. unfold valOKh,hK. destruct (Nat.odd ka);lia. Qed.
Theorem early_land ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> small_test j=true ->
 (2*j+5<=i<=12*ka)%nat -> LandP (PK ka) (Z.to_N (remT ka i j)).
Proof.
 intros K J T I. destruct (early_data ka i j K J I) as (E & R & C & B).
 destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 - destruct (low_windows ka i j J T (proj1 I) D) as (q & _ & W & _).
   assert (L:0<=remT ka i j) by (destruct R;lia).
   apply (Wok_land _ _ _ _ W);rewrite Z2N.id by exact L;[reflexivity|exact R].
 - exact (proj2 (land_tok ka ltac:(lia) i j _ J
    (valOKh_valOK ka ltac:(lia) i j (enough_exponent ka i j J ltac:(lia))) C E)).
Qed.
