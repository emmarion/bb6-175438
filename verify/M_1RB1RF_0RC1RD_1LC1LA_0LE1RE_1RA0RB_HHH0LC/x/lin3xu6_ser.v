From BusyCoq Require BB62 Helper TM.
From L3 Require lin3v21_three.
From L3 Require lin3e105_skel lin3e111_marg lin3e17_law lin3e51_sweepv lin3e714_train lin3e757_bound lin3i08_pass lin3v09_head lin3v09_site lin3v16_word.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e223_place lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e96_ind lin3e224_class lin3e787_stop lin3f01_tight lin3f01_trail lin3f01_enter lin3e699_guard lin3e699_pin lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex headFits measured.
From L3 Require Import lin3e478_moves lin3e331_unit lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Open Scope nat_scope.
Local Transparent lin3f01_trail.headFits.

From L3 Require lin3w26_lean lin3v21_fser lin3e478_seed.
(* lin3xu6_ser: THE TRAIL HEAD IS LEAN and the trail is a lean series, from the price of the tail pair alone: 960*Y < 2^pK <= 1280*Y with Y = Yq k i (2+t) at the pair's own indices (this is 15/4 < R <= 5 at every Cross stop),
   and 4^P0 cells left behind the lean unit.  Names no stop; pair meter (origin false).  lin3v21_three.leanHead's proof (lin3w26_lean.lean_head) with the indices as variables. *)
Local Notation leanGap := lin3v21_fser.leanGap.
Theorem series_lean_at n h a t g :
 let k:=level n in let m:=S n in let u:=turnsLeft m h in let i:=i0K k+(a-2) in
 3<=k -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false -> 2<=t -> expOK i (2+t) ->
 (960*Yq k i (2+t)<2^pK k)%Z -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (L6K k<=g)%N -> (lin3e93_sweep.p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z ->
 seriesT k (leanGap k i t g) t (tailSeed m+1) u (trlO k i t g [] (plan k (tailOffset m) (u-1))) /\ (14<tokJ k (i+2) (t+2))%Z.
Proof.
 intros k m u i K A4 Xa N T2 Ex Lo Hi Pay Lr.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i+2+2*u+leftCount m) by (unfold firstIndex,origin in Xa;unfold i;lia).
 pose proof (align_last m i u Z) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (lin3e134_tok.Yq_j1 k K i (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as J. change (S (1+t)) with (2+t) in J.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v in * by lia.
 assert (Yp:(0<=Yq k i (1+t))%Z) by lia.
 pose proof (lin3w26_lean.count_above k i t _ _ v B D ltac:(lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i t _ _ v B D Ex H Hi) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK k<=tokJ k i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y k ltac:(lia) i (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (t+1) with (1+t) by lia. lia. }
 assert (Tg:firstTag k (tailOffset m) (tailSeed m) v<>None).
 { unfold firstTag.
   destruct (lin3e478_seed.all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
   apply lin3w26_lean.tag_lean;[|exact X0].
   replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with t by lia.
   destruct (lin3w26_lean.price_split k i t (lin3e478_seed.start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
   apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia. }
 destruct (firstTag k (tailOffset m) (tailSeed m) v) as [p|] eqn:Tp;[|exfalso;exact (Tg eq_refl)].
 assert (Rm:lin3v09_head.exactRoom k i t g).
 { pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as Big. unfold lin3v09_head.exactRoom. unfold lin3v21_fser.leanGap in Lr. lia. }
 exact (plan_seriesT k _ _ v i t g p K B D ltac:(lia) Tp (or_intror Rm) H Exp Pay C).
Qed.
