From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e41_tow lin3e42_fast lin3e216_room lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_peak lin3e257_jump lin3e391_top lin3e230_cost lin3e391_range lin3e391_margin lin3e391_narrow lin3e297_threshold lin3e214_end lin3e421_seed lin3e421_gate lin3e297_saved lin3e288_reserve lin3e423_amount lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma born_interval d m u :
 let P:=dP d in let out:=snd (jumpR d m (born_fields d u) 2) in
 LvD d -> RegA P -> 0<=u -> top_budget d m (born_fields d u) 3 ->
 u-4096*p4 (P+P)<=gap_at P out<=u+32*p4 P.
Proof.
 intros P out L R U T.
 destruct (born_tests d m u L T) as (A & B & _).
 set (b:=sizeTest d (m,born_fields d u)). change (0<=b) in A.
 change (4*b<=4^Z.of_nat P) in B.
 pose proof (saved_bounds P (N.of_nat (born_mass P u-2)) 0 b R (Z.le_refl _) A B) as W.
 unfold P,out. rewrite (born_gap d m u U R). fold P b.
 change (u-4096*p4 (P+P)<=thirdGap P (save P (N.of_nat (born_mass P u-2)) 0 b)<=u+32*p4 P).
 pose proof (KR_R P (proj1 R)). pose proof (L_A P (proj1 R)).
 pose proof (proj1 (costs_positive P (proj1 R))).
 unfold born_mass in *. rewrite (p4_eq P). lia.
Qed.
Local Opaque jumpR gap_at narrow last_test.
Theorem born_short d m u x out h :
 let P:=dP d in
 LvD d -> RegA P -> (P+P+7<=h /\ h+3<=Pnx P)%nat ->
 offer_band h u -> top_budget d m (born_fields d u) 3 ->
 (x,out)=jumpR d m (born_fields d u) 2 ->
 gap_band P h (gap_at P out) /\ narrow d x out /\ last_test d x out.
Proof.
 intros P L R [Low High] V T Eq.
 unfold offer_band in V. pose proof (four_pos h).
 assert (U:0<=u) by lia.
 pose proof (born_interval d m u L R U T) as G. cbv zeta in G. rewrite <-Eq in G. cbn [snd] in G.
 pose proof (proj1 (two_visits d m u x out L R U T Eq)) as HN.
 fold P in G.
 pose proof (compare_p4 (P+P+7) h Low) as A. rewrite p4plus in A. change (p4 7) with 16384 in A.
 pose proof (compare_p4 (h+3) (Pnx P) High) as B. rewrite p4plus in B. change (p4 3) with 64 in B.
 pose proof (compare_p4 (S P) h ltac:(lia)) as M. rewrite fourS in M.
 assert (Band:gap_band P h (gap_at P out)) by (unfold gap_band;rewrite fourS;lia).
 exact (conj Band (conj HN (narrow_stop d h x out R Band HN))).
Qed.
