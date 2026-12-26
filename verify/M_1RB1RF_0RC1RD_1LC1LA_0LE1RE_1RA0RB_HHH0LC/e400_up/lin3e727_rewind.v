From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e714_train lin3e716_iter lin3e725_tag lin3e727_law lin3e727_object lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e223_place lin3e659_bound lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e437_six lin3e554_source lin3e653_start lin3e725_tag lin3e727_object.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e727_law.
Local Open Scope nat_scope.
Definition second_guards k u m t :=
 let d:=secondD k in let r:=initialUpper k in
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
Theorem second_rewind n k u m B t :
 let d:=secondD k in let r:=initialUpper k in let P:=Pnx (upperP k) in
 7<=k -> horizonX k<=u -> second_guards k u m t ->
 forall (f:bool) w c,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 scanning n 10 f P w (rearAfter d r u m t B) c ->
 exists dst y,c -[tm]->* dst /\ scanning n 10 (match t with 0=>f | S _=>false end) P y B dst /\
 y+savedCount d r u m t=w+t*(P+3)+m.
Proof.
 intros d r P K U. induction t as [|t IH];intros Can f w c Q L A.
 - exists c,w. split;[apply evstep_refl|]. split;[exact A|]. cbn [Nat.mul savedCount]. lia.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
   fold d r in H,J,Step,G.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V. fold d r in V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (second_strip_turn n f k (u+t) z (rearAfter d r u m t B) w c K ltac:(lia)
     H J Step G Q ltac:(fold d r h P;lia) A) as (v & Run & D).
   fold d r h P in D.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) v ltac:(lia) ltac:(fold z;lia) D)
      as (dst & y & Path & R & Y).
   exists dst,y. split;[exact (evstep_trans _ _ _ _ Run Path)|]. split;[destruct t;exact R|].
   cbn [savedCount]. fold h. fold z in Y. lia.
Qed.
