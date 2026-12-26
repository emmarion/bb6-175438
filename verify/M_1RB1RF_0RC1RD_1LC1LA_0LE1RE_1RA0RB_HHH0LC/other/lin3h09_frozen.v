From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d38_level0 lin3e197_span lin3e38_lvk lin3e98_frz0 lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e41_tow lin3e537_drive lin3e539_unwind lin3e9_inv lin3e240_guard lin3e9_ret lin3e224_rear lin3e227_relay lin3e20_asc lin3e25_body lin3e242_exit lin3e242_fall lin3e242_limit lin3e205_turn lin3h05_origin lin3h07_young lin3h07_all lin3h08_path.
Import ListNotations.
From L3 Require Import lin3e240_size lin3e136_gap lin3e213_train lin3e213_contact lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_reserve q p I g :
 let e:=finalSize q p in let V:=(ending4 q p I-Z.of_nat (g-lin3e98_frz0.Nfz p))%Z in
 scales4 q p -> within4 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 (Z.of_nat g-16*p4 e<=gdead e V /\ gdead e V<=Z.of_nat g)%Z.
Proof.
 intros e V H M G.
 pose proof (ending_bounds _ _ _ H M) as (U0 & U). fold e in U0,U.
 pose proof (lin3e240_size.rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (lin3e38_lvk.p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 pose proof (four_pos e). pose proof (four_pos p).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Local Opaque p4.
Lemma token_word l y r : 2<=y ->
 lin3w_wipe.CHr l [2;y] [Tp] r -[tm]->* lin3w_wipe.CHr l [] (lin3w_episodes.fw [2;y] [Tp]) r.
Proof.
 intro H. eapply evstep_trans.
 - exact (lin3w_wipe.walk_step_r l 2 [y] [Tp] r (le_n _) eq_refl).
 - exact (lin3w_wipe.walk_step_r l y [] _ r H (lin3w_wipe.startsPO'_wstep 2 [Tp] (le_n _))).
Qed.
Theorem shift_tokenT n Fb Q s m Bs y r Rt z :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) s m -> ge2 Bs -> 3<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftT n Fb Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAtT n Fb Rt (S Q) z dst.
Proof.
 intros ka Young Room Carry Ge Y Gap.
 rewrite <-(peel y r Y) in Gap.
 destruct (shift_roomO true n Fb Q s m Bs (lin3w_episodes.fw [2;y] [Tp]) r Rt z
   Young Room Carry Ge (lin3d38_level0.startsPO'_fw [2;y] [Tp] eq_refl) Gap) as (dst & Move & A).
 exists dst. rewrite left_true,free_true in *. split;[|exact A].
 exact (evstep_progress_trans _ _ _ _ (token_word _ y r ltac:(lia)) Move).
Qed.
Lemma store_death e b tail : Fin tail -> exists T, mk6 *> lin3e197_span.behind e b tail=den T 0inf.
Proof.
 intro R. assert (H:Fin (mk6 *> lin3e197_span.behind e b tail)).
 { unfold lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (T & E). exists T. exact E.
Qed.
Theorem frozen_round n Fb R Q ds ss C x v c p g tail :
 let ka:=level n in let r:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=PEof C in let e:=finalSize q p in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales4 q p -> (32*p4 e<=Z.of_nat g)%Z -> Fin tail ->
 drives (upperP ka) ds ss r C x v ->
 lin3m2_ahalf.WOv (S p) *> [S0]^^g *> tail=den R 0inf ->
 freeAtT n Fb R Q (zoneT ds ss [loose C v]) c ->
 exists y b T dst,
 (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 (b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z) /\
 mk6 *> lin3e197_span.behind e b tail=den T 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb T (S Q) (refill ds ss r y) dst.
Proof.
 intros ka r q e D B Young Room Scale Far F D0 Eq Free.
 destruct (open_upT _ _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Fb Q) R) as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 destruct (through4 q p D B g (ls (freeLeftT n Fb Q) (btoks Bs)) tail Scale Far Band Ready)
   as (out & Run & y & b & Yv & Bv & ->).
 rewrite Eq in Run. unfold contact_at in E. fold q D B in E. rewrite <-E in Run.
 destruct (store_death e b tail F) as (T & Store).
 specialize (Gap y T (upperP ka)). rewrite <-Store in Gap.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold lin3e242_limit.finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))). pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 (proj2 Yv)) as U2. clear - U2. lia. }
 destruct (shift_tokenT n Fb Q s m Bs y (lin3e197_span.behind e b tail) T _ Young Room Data Ge Y Gap)
   as (dst & Path & Out).
 assert (Res:b<=g /\ (Z.of_nat g-16*p4 e<=Z.of_nat b)%Z).
 { pose proof (lin3e240_guard.wake_band q D ltac:(destruct Scale;lia) (proj1 Band) (proj2 Band)) as M.
   assert (L:(Z.of_nat g-16*p4 e<=rest4 q p D g /\ rest4 q p D g<=Z.of_nat g)%Z)
     by exact (frozen_reserve q p (value q D) g Scale M Far).
   rewrite <-(proj1 Bv) in L. clear - L. lia. }
 exists y,b,T,dst. split;[exact Yv|]. split;[exact Bv|]. split;[exact Res|]. split;[exact Store|]. split;[|exact Out].
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run Path)).
Qed.
