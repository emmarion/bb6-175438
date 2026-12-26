From L3 Require lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e17_val lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e525_tick lin3e723_intro lin3e723_train lin3e727_six lin3e731_render lin3e731_word lin3e734_pair lin3e737_frozen lin3e737_ramp lin3e737_start lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_train lin3e723_intro lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e731_render lin3e727_six lin3e731_word lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e525_tick lin3e93_sweep lin3e734_pair lin3e737_ramp lin3e737_start lin3e737_frozen.
Local Open Scope nat_scope.
Theorem staged_slots r P q s g h :
 stagedRoom r P q -> ChSz P -> smallFee P g -> priceB P h -> residueB P h=3 ->
 funding r false P q 3 s ->
 exists a, funding (r+1+1) true (Pnx P) (overSlots P q) 3 a /\
 forall xs,vsweepV s (addRow P [sixGap P] (Some g) (Some h) xs)=vsweepV a xs.
Proof.
 intros Room Word A B R H.
 destruct (staged_A _ _ _ _ _ Room A H) as (d & T & F).
 destruct Room as ([Pos R0] & L & Q & U).
 assert (W:wideEnough P (q+P+4)) by (apply wider;lia).
 destruct (staged_B (r+1) P (q+P+4) d h ltac:(lia) ltac:(lia) Word W B F) as (a & E & I).
 rewrite R in I. exists a. split;[exact I|].
 pose proof (vobjZ_W _ _ _ (vobjX_Z _ _ _ E)) as J.
 intros xs. change (vsweepV s (VW (WM (sixGap P))::Aword P g::Bword P h::xs)=vsweepV a xs).
 assert (V:vitemV d (Bword P h)=Some a) by exact J.
 destruct P as [|P];[lia|].
 change (match vmk s (sixGap (S P)) with
   | Some u => match vobj u (OA (dtsN (S P)) g) with
       | Some v => vsweepV v (Bword (S P) h::xs) | None => None end
   | None => None end = vsweepV a xs).
 cbn [vobj vtrain] in T.
 destruct (vmk s (sixGap (S P))) as [u|] eqn:U0;[|discriminate].
 change (vobj u (OA (dtsN (S P)) g)=Some d) in T.
 rewrite T. cbn [vsweepV]. rewrite V. reflexivity.
Qed.
