From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e36_res lin3e92_inv lin3e83_law.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e109_gh lin3e331_pack lin3e33_trunc lin3e26_step lin3e108_l1s.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lead ka nn t G :=
 map (fun j => Z.to_N (tokJ ka (i0K ka+(nn-2)) j - 2)) (seq 3 (t-1)) ++ [G].
Lemma lead_ok ka nn t G R : 3<=ka -> expOK (i0K ka+(nn-2)) (t+1) ->
 rrOf ka nn t G [] R = trailR (lead ka nn t G) (den R 0inf).
Proof.
 intros K E. unfold rrOf,lead. rewrite trailR_app,map_map. cbn [trailR lin3e33_trunc.runsT].
 f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K (i0K ka+(nn-2)) j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
Lemma matches ks xs : kobsb ks xs=true -> Forall2 inItB (letters ks) (map toIt xs).
Proof.
 intro H. destruct (kobsb_ok ks xs H) as [ys [M ->]].
 unfold letters. rewrite <- (map_map toS XO ks). generalize dependent ys.
 generalize (map toS ks). clear. intros os ys H.
 induction H; cbn [map]; constructor; assumption.
Qed.
Theorem read_generated ka nn t g os R ks post xs :
 3<=ka -> expOK (i0K ka+(nn-2)) (t+1) ->
 pack ka (lead ka nn t g) os = Some (ks,post) ->
 kobsb ks xs=true ->
 rrOf ka nn t g [] (runsL ka os R) =
 itemsV (letters ks) (trailR post (den R 0inf)) /\
 Forall2 inItB (letters ks) (map toIt xs).
Proof.
 intros K E P C. rewrite lead_ok by assumption.
 exact (conj (pack_ok ka os _ _ _ R P) (matches _ _ C)).
Qed.
