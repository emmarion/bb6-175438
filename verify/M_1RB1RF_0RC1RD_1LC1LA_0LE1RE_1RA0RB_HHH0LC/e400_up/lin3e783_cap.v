From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e584_row lin3e626_kind lin3e631_shape lin3e655_edge lin3e687_row lin3e780_size lin3e781_handoff.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e780_size lin3e687_row lin3e626_kind lin3e631_shape lin3b2_rle lin3e655_edge lin3e781_handoff.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Lemma cap_tail k z t u R y :
 let C:=Pnx (dP (profile k (S z))) in
 let p:=earlyWidth t u (dbAt k (S z)) in
 suffix (markerKind t) (markerWidth k (S z) t u)=den R 0inf ->
 payBand p (PEof C) y -> lastTail k z R.
Proof.
 intros C p Tail Pay. set (q:=S C). set (w:=p+q+2).
 exists (earlyKind t),w,0,y. split;[lia|]. split.
 - change (payBand w q y).
   unfold C in Pay. rewrite even_scale in Pay. fold C q in Pay.
   unfold payBand in *. replace (w+q) with (p+(2*q+2)) by (unfold w;lia). exact Pay.
 - change (suffix (nextKind (earlyKind t) 0) (nextSize (earlyKind t) w q 0)=den R 0inf).
   rewrite <-Tail. unfold markerKind,markerWidth. rewrite even_scale. fold C q p.
   assert (Size:nextSize (earlyKind t) w q 0=evenWidth (earlyKind t) p (2*q+2)).
   { unfold w. destruct t.
     - change (p+q+2+S q=p+(2*q+2)+1). lia.
     - change (2+(p+q+2+S q)-2=p+(2*q+2)+1). lia. }
   rewrite Size. destruct t;reflexivity.
Qed.
