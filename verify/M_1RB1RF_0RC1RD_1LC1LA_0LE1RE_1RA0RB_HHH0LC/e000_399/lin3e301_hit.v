From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump lin3e257_peak lin3e287_limit lin3e216_room lin3e214_end lin3e288_reserve lin3e288_lifts lin3e288_class lin3e288_group lin3e292_room.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e290_peak lin3e289_part lin3e297_band lin3e301_visits lin3e300_group lin3e300_plan lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reset_group d x :
 phaseR (snd x)=3 ->
 reset_top d (fst x) (snd x)=snd (moveR d x).
Proof. destruct x as [a [[[j G] [g|]] [f|]]];try discriminate;reflexivity. Qed.
Local Opaque sizeTest moveR valid_exit collision.
Lemma loaded_collision d s r mode Q :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 regular d -> lin3e288_lifts.gates d -> loaded d (brief s) ->
 dated mode Q (brief s) -> clockAt Q=0 -> fits_at d mode Q r 4 ->
 collision d (jumpR d r (brief s) 3) /\ loaded d (new_top d r (brief s)).
Proof.
 intros D K H F R G B A C M.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (input_nonneg _ _ _ D H F) as N.
 pose proof (proj2 (lin3e290_peak.last_test d mode Q r (brief s) 4 D A) M) as Y.
 pose proof (earlier _ _ _ _ D N Y) as U.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 assert (V:forall i,i<=3 -> valid_exit d (sizeTest d (atR d i (r,brief s)))).
 { intros i I0.
   destruct (free_orbit d s r i D K H F Z0 (fun j J=>U j ltac:(lia)) I0)
     as (t & a & T & J & E).
   specialize (U i ltac:(lia)). rewrite E in U |- *. exact (valid_size _ _ _ D T J U). }
 rewrite jump_exact by exact L.
 pose proof (paid_group d (r,brief s) D R G Z0 B (V 0 ltac:(lia)) (V 1 ltac:(lia))
    (V 2 ltac:(lia)) (V 3 ltac:(lia)) (peak d _ 1 3 L N ltac:(lia))) as C3.
 split;[exact C3|].
 assert (Phase:phaseR (snd (atR d 3 (r,brief s)))=3) by (rewrite phase_at,Z0;reflexivity).
 unfold new_top. rewrite reset_group by exact Phase.
 exact (reset_loaded _ _ (proj1 R) Phase (V 3 ltac:(lia)) C3).
Qed.
Lemma loaded_gap d p j G :
 separation (S (Pnx (dP d))) p -> between_sizes (dP d) p G ->
 loaded d (j,G,None,None).
Proof.
 intros [K _] [H _]. change (rich (dP d) G).
 set (P:=dP d) in *. unfold rich. rewrite <-p4plus.
 pose proof (compare_p4 (6+(P+P)) (p+S (Pnx P)) ltac:(unfold Pnx;lia)) as T.
 rewrite p4plus in T. change (p4 6) with 4096%Z in T. lia.
Qed.
