From L3 Require lin3e20_zone lin3e212_short lin3e35_kap lin3e41_tow lin3e476_step lin3e550_first lin3e583_block lin3e583_four lin3e584_plan lin3e584_row lin3e597_cut lin3e626_kind lin3e628_ratio lin3e630_seed lin3e631_shape lin3e681_scale lin3e684_depth lin3e686_room lin3e687_link lin3e687_plan lin3e687_row lin3e688_leaf lin3e694_law.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e476_step lin3e583_four lin3e583_block lin3e584_row lin3e584_plan lin3e681_scale lin3e684_depth lin3e630_seed lin3e686_room lin3e550_first lin3e597_cut lin3e687_link lin3e687_row lin3e688_leaf lin3e687_plan lin3e694_law lin3e626_kind lin3e631_shape lin3e628_ratio lin3e212_short.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K altitude amount lin3e642_pay.visits_left.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
Local Opaque dbAt lin3e686_select.startDepth lin3e692_back.paidMarker.
Local Opaque lin3e694_back.paidOne.
Local Transparent lin3e606_gate.LevelInv.
Local Opaque lin3e93_sweep.p4 dP profile amount dbAt altitude.
Definition earlyKind (t:bool) := if t then FrozenV else PlainB.
Definition earlyWidth (t:bool) u e := u+e+(if t then 1 else 0).
Lemma drive_width k z t u :
 let d:=profile k z in let P:=dP d in let C:=Pnx P in
 let q:=S C in let e:=dbAt k z in let a:=S (u+e)-q in
 let s:=earlyKind t in let p:=earlyWidth t u e in let R:=PEof C in
 7<=k -> z+6<=k -> driveSize k z t u ->
 20<=a /\ a+6<=q /\ a+q=S (u+e) /\ evenReady s p R /\
 widthBudget (evenKind s) (evenWidth s p R) (S (Pnx C)) k.
Proof.
 intros d P C q e a s p R K L [H T].
 assert (A:k+3<=P0K k).
 { clear - K. induction K as [|k K IH].
   - pose proof (scale_large 7 (le_n _)). lia.
   - rewrite lin3e212_short.next_scale by lia. lia. }
 destruct (proj1 (reserve_space k z K ltac:(lia))) as [M B].
 pose proof (altitude_line k z) as F. rewrite <-price_at in F.
 pose proof (proj1 (touch_prices k z)) as J.
 unfold reserve_at in H. unfold a,q,R,C,P,d,p,s,e,earlyKind,earlyWidth.
 unfold widthBudget,stableSize,evenReady,PEof,Pnx,evenWidth,evenKind in *.
 destruct t;cbn [slack];repeat split;lia.
Qed.
Lemma first_blocks k z :
 let d:=profile k z in let r:=amount k z in
 7<=k -> z+6<=k -> fourFund d r 1 /\ fourFund d r 5.
Proof.
 intros d r K L.
 assert (B:initialBill d r /\ routePaid d r 0).
 { destruct (Nat.eq_dec z 0) as [E|E].
   - destruct (first_price k ltac:(lia)) as (x & X & _).
     destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
     destruct (caller_data k x y z K X Y ltac:(lia)) as (_ & _ & B & D).
     exact (conj B (D 0 ltac:(lia))).
   - set (a:=k-6-z).
     destruct (full_link k z a _ K ltac:(lia) ltac:(unfold a;lia)
        (ready_all k z a K ltac:(lia) ltac:(unfold a;lia)) (le_n _))
       as (_ & _ & _ & _ & _ & _ & _ & B & F & _).
     exact (conj B (F 0 (Nat.le_0_l _))). }
 destruct B as [(D & G & _) V].
 exact (conj (conj (fun h (I:1<=h<1+4)=>D h ltac:(lia)) G) V).
Qed.
