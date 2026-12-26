From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_loop lin3e227_relay lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_tick lin3e221_loop lin3e255_run lin3e255_depth lin3e38_up lin3e369_depth lin3e236_turns lin3e236_fresh lin3e229_window lin3e229_test lin3e137_cnt lin3e372_prefix lin3e372_fresh.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition refused ds ka i t ss :=
 upT closedTop ds 0%Z (balanceAt ka i t) ss []=None.
Theorem first_refusal d q n irr k i t l Rt a b e tail ss ss' c j :
 let ka:=level n in let ds:=root ka a b e::tail in
 3<=d -> 0<q<turns d ->
 TowD ds -> 2<=j -> window ka i t (q-1+j) -> 2*(k+4*q)<=cntA (S n) irr ->
 path q ds ka i t ss=Some ss' -> refused ds ka (i+8*q) (t+2*q) ss' ->
 TowerBoth n irr k i t l Rt ds ss c ->
 (forall p, p<=q -> exists mid, path p ds ka i t ss=Some mid) /\
 path (turns d) ds ka i t ss=None /\ phase ss'=phase ss+q /\
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (k+4*q) (i+8*q) (t+2*q) l Rt ds ss' dst.
Proof.
 intros ka ds D (P & U) T A W J X Ref H.
 split.
 - intros p B. replace q with (p+(q-p)) in X by lia.
   apply path_split in X. destruct X as (mid & E & _). eauto.
 - split.
   + destruct (path (turns d) ds ka i t ss) as [out|] eqn:E;[|reflexivity].
     replace (turns d) with (q+S (turns d-q-1)) in E by lia.
     apply path_split in E. destruct E as (mid & F & G). rewrite X in F. inversion F;subst mid.
     cbn [path] in G. unfold refused in Ref. rewrite Ref in G. discriminate.
   + exact (depth_prefix d D q P (Nat.lt_le_incl _ _ U) n irr k i t l Rt a b e tail
       ss ss' c j T A W J X H).
Qed.
Definition fullRow ka i t rs y w :=
 let st:=triple ka i t rs y in
 length (rsOf st)=S (S (length rs)) /\ bothPresent st /\
 passesU ka w (balanceAt ka (i+24) (t+6)) st /\ ready4 ka i t rs y.
Theorem fresh_refusal d n irr k i t l Rt rs y c j w :
 let ka:=level n in let ds:=[root ka 0 0 0] in let st:=triple ka i t rs y in
 3<=d -> 3<turns d ->
 lifts ka w -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j -> 2*(k+12)<=cntA (S n) irr ->
 TowerBoth n irr k i t l Rt ds [freshL rs y] c ->
 fullRow ka i t rs y w /\
 path 3 ds ka i t [freshL rs y]=Some [st] /\
 path (turns d) ds ka i t [freshL rs y]=None /\
 exists dst, c -[tm]->+ dst /\ TowerBoth n irr (k+12) (i+24) (t+6) l Rt ds [st] dst.
Proof.
 intros ka ds st D U L W A B J H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (first_three ka i t rs y j w 0 0 0 K L W A B (proj1 (proj2 H)))
    as (X & Len & Both & Pass & Ready).
 assert (T:TowD ds) by exact (conj (root_ok _ _ _ _ K) (conj I I)).
 assert (W1:window ka i t (3-1+S j)) by exact W.
 destruct (first_refusal d 3 n irr k i t l Rt 0 0 0 [] [freshL rs y] [st] c (S j)
    D ltac:(split;[lia|exact U]) T ltac:(lia) W1 J X (top_full _ _ _ _ Both) H)
    as (_ & Fail & _ & Run).
 split;[|exact (conj X (conj Fail Run))].
 unfold fullRow. replace (i+24) with (thrice nextEight i) by (unfold thrice,twice,nextEight;lia).
 replace (t+6) with (thrice twoExtra t) by (unfold thrice,twice,twoExtra;lia).
 exact (conj Len (conj Both (conj Pass Ready))).
Qed.
