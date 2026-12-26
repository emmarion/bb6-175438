From BusyCoq Require BB62 TM.
From L3 Require lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e227_relay lin3e228_loop lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_back lin3e236_push lin3e237_affine lin3e237_amount lin3e221_loop lin3e223_cycle lin3e226_space lin3e229_window lin3e229_test.
Import ListNotations.
From L3 Require Import lin3e237_meet lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reenter3 n b :
 (p4 (third (level n))<=2*Z.of_N (b-2))%Z ->
 (p4 (exitSize n)<=Z.of_nat (N.to_nat b))%Z.
Proof.
 intro H. pose proof (separate n) as G. cbv zeta in G.
 pose proof (lin3e213_train.four_pos (upperP (level n))).
 pose proof (lin3e213_train.four_pos (exitSize n)). lia.
Qed.
Theorem next_meet n N k i t l Rt rs y a h c j w :
 let ka:=level n in let rs':=after3 ka i t rs y in
 let k':=fourth fourMore k in let i':=fourth nextEight i in let t':=fourth twoExtra t in
 let y':=N.to_nat a in let R':=stored3 ka h Rt in
 let st:=triple ka i' t' rs' y' in
 rs<>[] -> ready4 ka i t rs y ->
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h ->
 (p4 (third ka)<=2*Z.of_N (a-2))%Z ->
 lifts ka w -> 2*thrice fourMore k'<=N -> window ka i' t' (S (S (S j))) ->
 2<=j -> length rs'=S (S (length rs)) -> S (S (length rs'))<=17*j ->
 Loop n N k' i' t' l R' (freshL rs' y') c ->
 last rs' 0%Z=next3 ka (last rs 0%Z) /\
 synced ka (last rs' 0%Z) (Z.of_nat (y'-2)) /\
 balance3 ka (last rs' 0%Z) (Z.of_nat (y'-2))=budget3 ka (last rs 0%Z) /\
 length (rsOf st)=S (S (length rs')) /\ ready4 ka i' t' rs' y' /\
 passesU ka w (balanceAt ka (thrice nextEight i') (thrice twoExtra t')) st /\
 exists dst, c -[tm]->+ dst /\ linked3 ka N k' i' t' l R' rs' y' dst.
Proof.
 intros ka rs' k' i' t' y' R' st R H M B W J V A D L U.
 destruct (issued_sync ka i t rs y a h ltac:(unfold ka,level;lia) R H M)
   as (T & E & X & Sync).
 fold rs' in E,Sync.
 split;[exact E|]. split.
 - replace (Z.of_nat (y'-2)) with (Z.of_N a-2)%Z by (unfold y';lia). exact Sync.
 - split;[rewrite E;exact (previous3 _ _ _ T X)|].
   exact (meet_third n N k' i' t' l R' rs' y' c j w (reenter3 _ _ B)
     ltac:(intro Q;rewrite Q in D;discriminate) W J V A L U).
Qed.
