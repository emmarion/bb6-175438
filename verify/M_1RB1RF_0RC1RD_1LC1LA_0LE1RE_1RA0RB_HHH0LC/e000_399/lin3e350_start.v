From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e236_fresh.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e216_room lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e243_range lin3e244_cap lin3e244_loop lin3e245_window lin3e251_loaded lin3e236_deposit lin3e251_deposit lin3e251_action lin3e251_resume lin3e251_loop lin3e251_offer lin3e253_space lin3e252_class lin3e252_amount lin3e252_tiny lin3e253_transfer lin3e253_offer lin3e253_link lin3e253_start lin3e93_sweep lin3e275_limit lin3e20_zone lin3e350_issue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma offer_congruent ka r h u rs y Rt e :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 front4 ka+front4 ka+6<=e -> (p4 e<=Z.of_nat y<=64*p4 e)%Z ->
 offers4 ka d z y Rt
   (fun a R => exists b, (p4 e<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 e)%Z /\
    (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z /\ R=tail4 ka (waiting4 ka b) Rt /\ pre4 ka (waiting4 ka b) /\
    syncedAt ka xs (N.to_nat a) (budget4 ka (last rs 0%Z))).
Proof.
 intros z d xs K R F Len Al D B g gf rho m s inc St M Y.
 destruct (transfer4 ka r h u rs y g gf rho m s inc K R F Len Al St M Y)
    as (_ & Sync & _).
 destruct (offer_place ka d z y Rt e K ltac:(clear - D;lia) (proj1 B) g gf rho m s inc St M Y)
   as (R' & (b & Gap & Issue & ->) & Run).
 exists (stored4 ka b Rt). split;[|exact Run].
 pose proof (issued_bound ka r h u rs y _ b K F Len Al Issue) as T.
 pose proof (compare_p4 (front3 ka) e ltac:(clear - D;unfold front4,Pnx in D;lia)).
 exists b. split;[clear - B Gap T H;lia|].
 split;[exact (issued_mod ka r h u rs y _ b e K F Len Al ltac:(clear - D;unfold front4,Pnx in D;lia) (proj1 B) Issue)|].
 exact (conj (stored_eq ka b Rt) (conj (train4_room ka e b K D Gap) Sync)).
Qed.
Theorem start_congruent n N k i t m l Rt r h u rs y c j w w' e :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let v:=budget4 ka (last rs 0%Z) in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 10+length rs+u<=h -> length rs<=u ->
 (2*Z.of_nat (ka+9)+2<=32*Z.of_nat (u-length rs))%Z ->
 front4 ka+front4 ka+6<=e -> (p4 e<=Z.of_nat y<=64*p4 e)%Z ->
 rs<>[] -> (p4 (odd4 n)<=Z.of_nat y)%Z ->
 Stack3 n N k i t m l Rt r h u (freshL rs y) c ->
 seed4 ka r h u rs y /\ allows4 ka v /\ length xs=2+length rs /\
 exists a b dst, (p4 e<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 e)%Z /\
    (Z.of_nat b mod 4=Z.of_nat (y-2) mod 4)%Z /\ c -[tm]->+ dst /\
 Linked4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a v (waiting4 ka b) dst.
Proof.
 intros ka z d xs v E Q W W' J V A L D Dr Mod G Gap R Y H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 H) as F. pose proof (proj1 (proj2 H)) as Al.
 split;[exact (conj R (conj F (conj Al (conj Dr Mod))))|].
 split;[exact (saved4_guard ka r h u rs y K R F D Dr Mod Al)|].
 assert (D':5+length rs+u<=h) by lia.
 pose proof (offer_congruent ka r h u rs y Rt e K R F D' Al G Gap) as O.
 destruct (block128 n N k i t m l Rt r h u rs y c j w w' _
    E Q W W' J V A L D' Y O H)
    as (Len & R' & a & dst & (b & Bound & Residue & -> & Pre & S0) & _ & B & Run & Next).
 fold ka z d xs in Len. split;[exact Len|].
 exists (N.to_nat a). exists b. exists dst. split;[exact Bound|]. split;[exact Residue|]. split;[exact Run|].
 split;[intro P;rewrite P in Len;discriminate|].
 exact (conj B (conj S0 (conj Pre Next))).
Qed.
