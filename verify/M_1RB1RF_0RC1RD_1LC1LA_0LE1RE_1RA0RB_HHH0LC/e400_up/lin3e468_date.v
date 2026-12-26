From L3 Require lin3e221_loop lin3e228_loop lin3e257_budget lin3e283_scheme lin3e288_table lin3e336_rows lin3e346_reset lin3e368_opening lin3e374_dates lin3e38_k2 lin3e390_depth lin3e390_span lin3e419_tune lin3e41_tow lin3e420_clock lin3e42_fast lin3e435_exact lin3e435_six lin3e454_base lin3e468_land.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e257_budget lin3e283_scheme lin3e390_depth lin3e228_loop lin3e374_dates lin3e390_span lin3e419_tune lin3e38_k2 lin3e420_clock lin3e435_exact lin3e435_six lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e336_rows lin3e42_fast lin3e288_table lin3e468_land lin3e346_reset.
Local Open Scope nat_scope.
Local Opaque rows_at outputB lin3e227_relay.balanceAt lin3e316_place.behind TInv scheduled lin3e285_index.payable_at.
Theorem reserve795 n w tail high src final low st a out :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in
 uniform 3 D -> residues (D 2) ->
 exact_prices ka irr 24 592 3 fourMode 203 ->
 window ka (indexB irr 24 592) (waitB irr 24 592) 205 ->
 DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src ->
 length low=1 -> rows_at ds fourMode 795 (remB ka irr 24 795) final=low++st::a::out ->
 Reserve (dP (D 2)) (brief a).
Proof.
 intros ka irr D ds G Res Good W Start L Rows.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (four_ready ka w K) as T.
 pose proof (proj1 clocks592) as Cl.
 pose proof (proj2 (proj1 (charge_equiv 3 n irr bottomSix tail 3 (ka+7) (ka+8) 3
   (ka+9) (ka+10) w 24 fourMode 592 high src 3 203 ltac:(lia) T G Cl W Start)) Good) as P.
 pose proof (origin_feed ka irr 24 592 204 3 2 K ltac:(lia) W) as F.
 destruct Start as [X H]. fold ka irr in X,H.
 set (ss:=rows_at ds fourMode 592 (remB ka irr 24 592) high) in *.
 destruct ss as [|s [|t [|y rest]]].
 - exact (False_rect _ (proj1 (proj2 H))).
 - exact (False_rect _ (proj2 X)).
 - exact (False_rect _ (proj2 (proj2 X))).
 - destruct low as [|b [|b' more]];try discriminate L.
   refine (through_two (D 0) (D 1) (D 2) (D 3) fourMode 592 203 2 b st a out
     (proj1 Cl) eq_refl (proj1 (proj2 Cl)) eq_refl (proj1 (proj2 (proj2 Cl)))
     (regA_PL ka 3 K) Res eq_refl _).
   exists s,(t::y::rest),(remB ka irr 24 592),(feedB ka irr 24 592).
   exists (D 4),high,final.
   refine (conj T (conj (hres2_K ka K) (conj (proj1 H)
      (conj (proj2 (proj1 (proj2 H))) (conj X (conj _ (conj P _))))))).
   + intros i J. apply F. lia.
   + change (rows_at ds fourMode 795 (feedB ka irr 24 592 203) final=b::st::a::out) in Rows.
     rewrite (F 203 (le_n _)) in Rows. exact Rows.
Qed.
