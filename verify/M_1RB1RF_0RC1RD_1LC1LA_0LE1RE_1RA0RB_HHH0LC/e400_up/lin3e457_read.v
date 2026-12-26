From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e26_step lin3e35_kap lin3e92_inv lin3e94_reg lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e331_pack lin3e331_read lin3e111_item lin3e123_chk lin3e123_tg lin3e130_cy lin3e107_cfold lin3e452_place.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma read_full ka i t G R : 3<=ka -> expOK i (t+1) ->
 remaining_side ka i t G R=trailR (GsT ka i t G) (den R 0inf).
Proof.
 intros K E. unfold remaining_side,GsT,rzT.
 rewrite trailR_app,map_map. cbn [trailR]. f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K i j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
Theorem sweep_generated ka i t G os R ks post xs s u v :
 3<=ka -> expOK i (t+1) ->
 pack ka (GsT ka i t G) os = Some (ks,post) ->
 kobsb ks xs=true -> Forall fzI xs -> cchk u xs=Some v -> fitsT s (toT u) ->
 exists dst, fitsT dst (toT v) /\
 remaining_side ka i t G (runsL ka os R)
   =itemsV (letters ks) (trailR post (den R 0inf)) /\
 StepOKC s (itemsV (letters ks)) (ilen (letters ks)) dst.
Proof.
 intros K E P C F X H.
 pose proof (matches _ _ C) as Cl.
 destruct (TG_fold _ _ _ (cchk_ok _ _ _ X F) _ _ Cl H) as (dst & Go & A).
 exists dst. split;[exact A|]. split;[rewrite read_full by assumption;exact (pack_ok ka os _ _ _ R P)|]. exact (sweep_lawCY _ _ _ Go).
Qed.
