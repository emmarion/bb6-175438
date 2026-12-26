From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free lin3e228_loop lin3e227_relay lin3e228_two.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_tick lin3e255_run lin3e38_up lin3e255_free lin3e236_turns lin3e236_fresh lin3e229_window lin3e229_trails lin3e229_test.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma top_full d st x r : bothPresent st ->
 upT closedTop [d] x r [st] []=None.
Proof.
 destruct st as [[[rs G] [g|]] [f|]];intro H;try contradiction.
 cbn [upT]. unfold upSd,upSP,upSF. cbv zeta.
 match goal with |- context [match ?car with Some _ => _ | None => _ end] =>
    let ty:=type of car in unify ty (option (list Z * Z * Z)); destruct car as [[[rs1 y] s]|] end;
    reflexivity.
Qed.
Lemma first_three ka i t rs y j w a b e :
 let ds:=[root ka a b e] in let st:=triple ka i t rs y in
 let h:=thrice nextEight i in let f:=thrice twoExtra t in
 3<=ka -> lifts ka w -> window ka i t (S (S (S j))) ->
 2<=j -> S (S (length rs))<=17*j -> Aligned ka i t (freshL rs y) ->
 path 3 ds ka i t [freshL rs y]=Some [st] /\
 length (rsOf st)=S (S (length rs)) /\ bothPresent st /\
 passesU ka w (balanceAt ka h f) st /\ ready4 ka i t rs y.
Proof.
 intros ds st h f K W V A L H.
 destruct (fresh_step ka (balanceAt ka i t) rs y) as (U & T & Z0).
 set (one:=advance ka i t (freshL rs y)).
 change (trainOnly one) in T. change (length (rsOf one)=S (length rs)) in Z0.
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
 destruct (after_two ka (nextEight i) (twoExtra t) one T) as (U1 & U2 & L2 & R & B).
 destruct (free_ready ka i t _ _ K V U H ltac:(change (length rs<=17*S (S (S j)));lia)) as (F & H1).
 destruct (free_ready _ _ _ one _ K V1 U1 H1 ltac:(lia)) as (F1 & H2).
 destruct (free_ready _ _ _ _ _ K V2 U2 H2 ltac:(lia)) as (F2 & H3).
 destruct (three_trails ka w (nextEight i) (twoExtra t) j one K W T V1 A ltac:(lia)
   H1 H2 H3) as (Pass & F3).
 split.
 - pose proof (free_tick ka i t _ a b e [] [] U F) as P.
   pose proof (free_tick _ _ _ one a b e [] [] U1 F1) as Q.
   pose proof (free_tick _ _ _ _ a b e [] [] U2 F2) as X.
   unfold tick in P,Q,X. unfold ds. cbn [path]. rewrite P. fold one. rewrite Q,X. reflexivity.
 - split;[exact (eq_trans R (f_equal S Z0))|].
   exact (conj B (conj Pass (conj (conj H F) (conj (conj H1 F1)
      (conj (conj H2 F2) (conj H3 F3)))))).
Qed.
