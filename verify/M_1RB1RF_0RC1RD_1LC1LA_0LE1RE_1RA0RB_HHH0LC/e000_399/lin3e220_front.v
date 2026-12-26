From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e115_entry lin3e89_tokj lin3e89_pop lin3e92_crossz lin3e83_law lin3e92_inv lin3e89_climb.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_gap ka nn b :
 (3<=ka)%nat -> fitsK ka nn -> (b+4<=nn)%nat ->
 let i:=i6K ka b in
 valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 exists g, tok1 ka (i4K ka b)-2=Z.of_nat g+roomK ka (b+2) /\
  15*remT ka i 2=15*Z.of_nat g-bA15 ka (b+2).
Proof.
 intros K F J i V C.
 pose proof (tok2_first ka nn K F b J) as X. fold (i6K ka b) in X. fold i in X.
 pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold expOK,valOK in *;lia)) as T.
 destruct (arr_vals ka nn (b+2) K F ltac:(lia)) as (s & n & _ & _ & _ & A & _).
 destruct (land_reg ka K i 2 (le_n 2) V C (remT ka i 2) ltac:(lia)) as (Y & _).
 exists (Z.to_nat (tok1 ka (i4K ka b)-2-roomK ka (b+2))).
 unfold i4K. lia.
Qed.
Definition permit3 ka i :=
 valOKh ka i 3 /\ capK ka<=tokJ ka i 3 /\ bandR ka i 3=true.
Lemma entry10 ka a : EntryOKb ka a=true ->
 capK ka<=tokJ ka (i8K ka a) 2 /\ permit3 ka (i10K ka a).
Proof.
 intro E. unfold EntryOKb in E. do 3 (apply andb_prop in E as [E _]).
 apply andb_prop in E as [E B]. apply andb_prop in E as [E C].
 apply andb_prop in E as [E V]. apply andb_prop in E as [_ A].
 apply Z.leb_le in A,C. exact (conj A (conj (vOKh_ok _ _ _ V) (conj C B))).
Qed.
Lemma prepare3 ka i : (3<=ka)%nat -> permit3 ka i ->
 valOK ka i 2 /\ capK ka<=tokJ ka i 2 /\ valOK ka i 3.
Proof.
 intros K (H & C & _).
 pose proof (valOKh_valOK ka K i 3 H) as V.
 pose proof (valOK_i ka K i 3 ltac:(lia) V).
 pose proof (tokJ_anti ka i 2 3 ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold valOK in *. lia.
Qed.
Lemma single_token (Bs:list N) x y z :
 map Z.of_N (rev Bs)++[x]=[y;z] -> Bs=[Z.to_N y] /\ x=z.
Proof.
 intro E. apply (f_equal (@length Z)) in E as L.
 rewrite length_app,length_map,length_rev in L.
 destruct Bs as [|v [|w b]]; cbn [length] in L;try lia.
 cbn [rev app map] in E. injection E as A B. split;[f_equal;lia|exact B].
Qed.
