From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_cycle lin3e226_space lin3e227_relay lin3e38_up lin3e228_free lin3e228_loop lin3e228_two lin3e229_window lin3e229_facts lin3e229_test lin3e229_trails lin3e230_tight lin3e236_fresh lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition thrice (f:nat->nat) v:=twice f (f v).
Definition triple ka i t rs y :=
 twoTurns ka (nextEight i) (twoExtra t) (advance ka i t (freshL rs y)).
Definition usable ka i t st :=
 Aligned ka i t st /\ fits ka (balanceAt ka i t) st.
Definition ready4 ka i t rs y :=
 let st:=freshL rs y in let a:=advance ka i t st in
 let b:=advance ka (nextEight i) (twoExtra t) a in
 usable ka i t st /\
 usable ka (nextEight i) (twoExtra t) a /\
 usable ka (twice nextEight i) (twice twoExtra t) b /\
 usable ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y).
Theorem fresh_turns n N k i t l Rt rs y c j w :
 let ka:=level n in let st:=triple ka i t rs y in
 let h:=thrice nextEight i in let f:=thrice twoExtra t in
 let b:=thrice fourMore k in
 (p4 (exitSize n)<=Z.of_nat y)%Z ->
 lifts ka w -> 2*b<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length (rsOf st)=S (S (length rs)) /\
 passesU ka w (balanceAt ka h f) st /\
 fits ka (balanceAt ka h f) st /\ funded ka y st /\
 ready4 ka i t rs y /\
 exists dst, c -[tm]->+ dst /\ Loop n N b h f l Rt st dst.
Proof.
 intros ka st h f b Y W J V A L H.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (fresh_step ka (balanceAt ka i t) rs y) as (U & T & Z0).
 set (one:=advance ka i t (freshL rs y)).
 change (trainOnly one) in T. change (length (rsOf one)=S (length rs)) in Z0.
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 assert (L0:length (rsOf (freshL rs y))<=17*S (S (S j))) by (change (length rs<=17*S (S (S j)));lia).
 assert (L1:length (rsOf one)<=17*S (S j)) by lia.
 destruct (loop_step n N k i t l Rt _ c _ ltac:(unfold b,thrice,twice,fourMore in J;unfold fourMore;lia)
    V L0 U H) as (mid & c1 & r & _ & P & Q & H1).
 destruct (two_turns n N (fourMore k) (nextEight i) (twoExtra t) l Rt one c1 (S j)
   J V1 ltac:(lia) ltac:(lia) T H1) as (_ & R & c2 & c3 & X & Z1 & H2 & H3).
 destruct (three_trails ka w (nextEight i) (twoExtra t) j one K W T V1 A ltac:(lia)
   (proj1 H1) (proj1 H2) (proj1 H3)) as (B & F).
 split;[exact (eq_trans R (f_equal S Z0))|]. split;[exact B|]. split;[exact F|].
 split.
 - exact (fresh_price n rs y (balanceAt ka i t) (balanceAt ka (nextEight i) (twoExtra t))
      (balanceAt ka (twice nextEight i) (twice twoExtra t)) Y (proj1 H)
      (proj2 (window_info _ _ _ _ _ K V L0)) (proj1 H1) (proj2 (window_info _ _ _ _ _ K V1 L1))).
 - split.
   + destruct (after_two ka (nextEight i) (twoExtra t) one T) as (_ & _ & L2 & _).
     pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
     split;[exact (conj (proj1 H) (proj2 (window_info _ _ _ _ _ K V L0)))|].
     split;[exact (conj (proj1 H1) (proj2 (window_info _ _ _ _ _ K V1 L1)))|].
     split;[exact (conj (proj1 H2) (proj2 (window_info _ _ _ _ _ K V2
       ltac:(rewrite L2;lia))))|exact (conj (proj1 H3) F)].
   + exists c3. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Q)
     (progress_trans _ _ _ _ X Z1)) H3).
Qed.
