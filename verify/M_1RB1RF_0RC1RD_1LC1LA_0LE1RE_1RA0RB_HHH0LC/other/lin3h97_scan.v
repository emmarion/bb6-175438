From L3 Require lin3e227_upper lin3e41_tow lin3e573_order lin3e659_bound lin3e716_iter lin3e725_tag lin3f26_generic.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Definition guardsW (d:ldat) (r:Z) u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ canKeep d r v z /\ pricesFit d r v z /\
 (h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r v h)%Z)).
Lemma guards_weak d r u m t : lin3f26_generic.row_guards d r u m t -> guardsW d r u m t.
Proof. intros G a A. destruct (G a A) as (H & J & K & F). exact (conj H (conj K (conj F (or_introl J)))). Qed.
Lemma savedW_le d r u m t : guardsW d r u m t -> savedCount d r u m t<=m.
Proof.
 intro Can. induction t as [|t IH0];[exact (le_n _)|].
 pose proof (proj2 (proj2 (proj2 (Can t ltac:(lia))))) as V.
 specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. cbv zeta in V. lia.
Qed.
