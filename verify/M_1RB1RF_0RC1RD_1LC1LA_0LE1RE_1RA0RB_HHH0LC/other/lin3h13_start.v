From BusyCoq Require Individual62 TM.
From L3 Require lin3e213_train lin3e221_loop lin3e223_place lin3e233_train lin3e242_limit lin3e279_rows lin3e93_sweep lin3h05_origin lin3h07_all lin3h07_free lin3h09_down lin3h09_frozen lin3h09_side lin3h10_route lin3h11_token lin3h12_route lin3r_rules.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e279_rows lin3e233_train lin3e242_limit lin3e213_train lin3h09_frozen lin3h09_down lin3h09_side lin3h10_route lin3h11_token lin3h07_all lin3h07_free lin3h05_origin lin3h12_route lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Opaque lin3e577_tick.goesUp roomAtO.
Theorem stepY n Fb tail Q a s g z a1 s1 g1 z1 c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) /\ roomAtO true n Q ->
 routeAtD (upperP ka) (lineT ka Q) a s g z a1 s1 g1 z1 -> (s<s1 -> (32*p4 s1<=Z.of_nat g)%Z) ->
 irrFar n Fb a s g tail Q z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb a1 s1 g1 tail (S Q) z1 dst /\
  (s<s1 -> g1<=g /\ (Z.of_nat g-16*p4 s1<=Z.of_nat g1)%Z).
Proof.
 intros ka (Young & Room) V Pay Far.
 destruct V as [death s g z w U|d ds row ss p b j E H S0a|ds ss C x v p g q D B Dr Sc].
 - destruct Far as (F & R & Side & Free). rewrite <-free_true in Free.
   pose proof (free_upO true n Fb R Q z w c Young Room Free) as X.
   rewrite index_true,count_true in X. destruct (X U) as (dst & Run & A).
   exists dst. split;[exact (progress_evstep _ _ _ Run)|]. rewrite free_true in A.
   split;[exact (conj F (ex_intro _ R (conj Side A)))|]. intro L. lia.
 - unfold j in *. clear j. set (f0:=3+z3 (lin3e279_rows.child_size (d::ds)) p) in *. assert (L:S (S p)<f0) by (unfold f0,z3;lia). pose proof (Pay L) as Pay2. clear Pay. rename Pay2 into Pay.
   pose proof (paidG_eq p) as Pd. assert (Mo:=four_le p f0 ltac:(clear - L;lia)).
   pose proof (four_pos f0) as Po.
   assert (Paid:paidG p<=b) by (clear - Pd Mo Po Pay;lia).
   assert (High:(16*p4 f0<=Z.of_nat b)%Z) by (clear - Po Pay;lia).
   destruct (exit_stepT n Fb Q d ds row ss c p b tail E S0a Paid High Young Room H Far)
     as (dst & Low & Price & (_ & Le & Lo) & Move & A).
   exists dst. split;[exact (progress_evstep _ _ _ Move)|]. split;[exact A|].
   intros _. split;[exact Le|]. change (Z.of_nat b-8*p4 f0<=Z.of_nat (gapT (d :: ds) (row :: ss) (lineT ka Q) p b))%Z in Lo. clear - Po Lo. lia.
 - assert (L:S p<finalSize q p) by (unfold finalSize;lia). specialize (Pay L).
   destruct Far as (F & R & Side & Free).
   destruct (frozen_round n Fb R Q ds ss C x v c p g tail Young Room Sc Pay F Dr Side Free)
     as (y & b & T & dst & (Ye & Yv) & (Be & Bv) & (Le & Lo) & Store & Move & A).
   fold q D B in Ye,Be. rewrite <-Ye,<-Be,!Nat2Z.id.
   exists dst. split;[exact (progress_evstep _ _ _ Move)|].
   split;[exact (conj F (ex_intro _ T (conj Store A)))|]. intros _. exact (conj Le Lo).
Qed.
Theorem scheduleY n Fb tail k Q a s g z b e h w c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> (0<k -> roomAtO true n (Q+k-1)) ->
 routeActionsD (upperP ka) (fun J=>lineT ka J) Q k a s g z b e h w ->
 (38*p4 e<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z c ->
 exists dst, c -[tm]->* dst /\ irrFar n Fb b e h tail (Q+k) w dst /\
  (Z.of_nat g-24*p4 e<=Z.of_nat h)%Z /\ h<=g.
Proof.
 intros ka Q1 Room A Res Far.
 refine (run_general (fun J a s g z c=>irrFar n Fb a s g tail J z c) (upperP ka) (fun J=>lineT ka J)
   (fun J=>(J<first_dateO true ka -> 1<=J) /\ roomAtO true n J) _ k Q a s g z b e h w c g A _ Res _ (le_n _) Far).
 - intros J a0 s0 g0 z0 a1 s1 g1 z1 c0 Ok V Pay Y. exact (stepY n Fb tail J a0 s0 g0 z0 a1 s1 g1 z1 c0 Ok V Pay Y).
 - intros i Hi. split;[lia|]. apply (earlier_roomO true n i (Q+k-1));[lia|]. apply Room. lia.
 - pose proof (four_pos s). lia.
Qed.
