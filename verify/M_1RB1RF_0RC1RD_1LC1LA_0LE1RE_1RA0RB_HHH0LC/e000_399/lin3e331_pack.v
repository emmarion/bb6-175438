From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e108_l1 lin3e111_item lin3e123_chk lin3e9_inv lin3e331_unit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint pack ka (pre:list N) (os:list obL) : option (list kob * list N) :=
 match os with
 | [] => Some ([],pre)
 | OFull (g,gs)::tail =>
   match pack ka gs tail with
   | Some (ks,post) => Some (packA pre (PK ka) g :: ks,post)
   | None => None end
 | OLean 0 _ _ _ _ :: _ => None
 | OLean (S k) j t g gs :: tail =>
   match pack ka gs tail with
   | Some (ks,post) => Some (packA (pre++fast_lean (S k) j t) (S k) g :: ks,post)
   | None => None end
 end.
Definition letters ks := map (fun x => XO (toS x)) ks.
Theorem pack_ok ka os : forall pre ks post R, pack ka pre os=Some (ks,post) ->
 trailR pre (den (runsL ka os R) 0inf) =
 itemsV (letters ks) (trailR post (den R 0inf)).
Proof.
 induction os as [|[[g gs]|[|k] j t g gs] os IH]; intros pre ks post R H;
 cbn [pack] in H; try discriminate.
 - injection H as <- <-. reflexivity.
 - destruct (pack ka gs os) as [[xs endgs]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [runsL fst snd].
   rewrite packed_unit by (unfold PK;lia). rewrite trailRuns_den,(IH _ _ _ R E). reflexivity.
 - destruct (pack ka gs os) as [[xs endgs]|] eqn:E; [|discriminate].
   injection H as <- <-. cbn [runsL]. unfold leanRuns.
   rewrite trailRuns_den,lean_fast,<-trailR_app.
   fold (runsA (S k) (Some g) (trailRuns gs (runsL ka os R))).
   rewrite packed_unit by lia. rewrite trailRuns_den,(IH _ _ _ R E). reflexivity.
Qed.
