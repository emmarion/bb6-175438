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
From L3 Require Import lin3e216_room lin3e221_loop lin3e223_cycle lin3e226_space lin3e227_relay lin3e228_loop lin3e228_two lin3e229_window lin3e230_fire lin3e235_link lin3e236_turns lin3e236_fresh lin3e236_measure lin3e236_deposit lin3e236_place lin3e236_back lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourth f v := f (thrice f v).
Definition after3 ka i t rs y :=
 rebuilt ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) (triple ka i t rs y).
Theorem push_third n N k i t l Rt rs y c j w z :
 let ka:=level n in let rs':=after3 ka i t rs y in
 exitSize n<=z -> front3 ka+5<=z -> (p4 z<=Z.of_nat y)%Z ->
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j ->
 Loop n N k i t l Rt (freshL rs y) c ->
 length rs'=S (S (length rs)) /\
 exists a h dst, (p4 (third ka)<=2*Z.of_N (a-2))%Z /\ (p4 z<=3*Z.of_nat h)%Z /\
 ready4 ka i t rs y /\
 issued ka (thrice nextEight i) (thrice twoExtra t) (triple ka i t rs y) a h /\
 c -[tm]->+ dst /\
 Loop n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t) l
   (stored3 ka h Rt) (freshL rs' (N.to_nat a)) dst.
Proof.
 intros ka rs' S0a D Y W J V A L H.
 destruct (fresh_turns n N k i t l Rt rs y c j w
   (Z.le_trans _ _ _ (compare_p4 _ _ S0a) Y) W
   ltac:(unfold fourth in J;change (2*S (S (S (S (thrice fourMore k))))<=N) in J;lia) V A L H)
   as (Len & Pass & F & G & Ready & top & P & H3).
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
 pose proof (window_next _ _ _ _ V2 A) as V3.
 set (b:=thrice fourMore k) in *. set (u:=thrice nextEight i) in *.
 set (v:=thrice twoExtra t) in *. set (st:=triple ka i t rs y) in *.
 destruct (measured_loop n N b u v l Rt st top y w H3 F Pass G) as (c1 & Q & E).
 destruct (place3 n N b u v l Rt st y c1 w z D Y Pass E) as (c2 & T & M).
 destruct (placed_resume n N b u v l Rt st z c2 j (proj1 (proj2 H3))
   (proj1 (proj2 (proj2 (proj2 H3)))) J V3 (proj1 H3) F M)
   as (a & h & B & K & O & R).
 unfold resumed in R. cbv zeta in R. rewrite as_fresh in R.
 destruct R as (U & _ & mid & dst & w0 & _ & X & Y0 & Z0).
 split;[exact (eq_trans U Len)|]. exists a,h,dst.
 exact (conj B (conj K (conj Ready (conj O (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Q)
   (progress_trans _ _ _ _ T (progress_trans _ _ _ _ X Y0))) Z0))))).
Qed.
