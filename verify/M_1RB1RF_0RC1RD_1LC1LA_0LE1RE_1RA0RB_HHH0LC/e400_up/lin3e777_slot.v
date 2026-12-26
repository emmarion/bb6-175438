From BusyCoq Require BB62.
From L3 Require lin3e11_inv lin3e15_ucls lin3e17_ret lin3e20_asc lin3e20_zone lin3e30_lv2 lin3e35_hcr lin3e35_kap lin3e38_sz lin3e39_ncfz lin3e41_fin lin3e41_tow lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_turn lin3e767_cross lin3e772_index lin3e774_residue lin3e775_budget lin3e775_child lin3e775_clock lin3e775_law lin3e775_path lin3e775_seed lin3e775_slot lin3e775_walk lin3e776_enough lin3e777_child lin3e9_inv lin3e9_unit lin3m2_ahalf lin3r_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3m2_ahalf lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e30_lv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e15_ucls lin3e41_tow lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e695_turn lin3e767_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR rowIn.
From L3 Require Import lin3e775_law lin3e775_path lin3e775_clock lin3e775_child lin3e775_walk lin3e775_budget lin3e41_fin lin3e774_residue lin3e776_enough lin3e777_child lin3e38_sz lin3e35_kap lin3e35_hcr lin3e9_unit lin3e772_index.
Local Open Scope Z_scope.
Lemma switch_limit P x : RegSz P -> switchBand P x -> (x<=AP P)%Z.
Proof.
 intros R B. unfold switchBand,chargeAt,scale in B.
 rewrite lin3e38_sz.AP_R by exact R. pose proof (pow4_L P) as L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (LpN_lin P). pose proof (proj1 R). lia.
Qed.
Definition switchPrice d x g :=
 let P:=dP d in overPrice P x /\ switchBand P x /\
 (exists k,(3<=k)%nat /\ d=d4K k 0 0 0) /\
 enoughSlot P g.
From L3 Require Import lin3e39_ncfz.
Local Open Scope Z_scope.
Local Opaque mZ lin3e40_w4.c4h lin3e38_lvl.PL overPrice switchBand contactData sixGap priceSeek stopped shorter.
Lemma switch_short_cost d x g a c :
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 switchPrice d x g -> x mod mZ (dh d)=dc d -> contactData P x G a c ->
 let '(n,T,v):=priceSeek P x in let q:=(P+(P-n))%nat in
 (n<=P)%nat /\ 6<=v /\ shorter P a c G n T v /\
 (4100<=g)%N /\ shortCost q n T<=Z.of_N g-4.
Proof.
 intros P G [High [Band [(k & K & E) Gate]]] M C.
 subst d. unfold G in C. unfold P in C,High,Band.
 cbv beta iota zeta delta [d4K dc dh dP dcl ue ucb3] in C,M,High,Band.
 pose proof (switch_child k x a c K M High Band C) as Step.
 change (let '(n,T,v):=priceSeek P x in
   stopped P (k+9) (lin3e775_seed.lowStart P x) n T v /\ shorter P a c G n T v) in Step.
 destruct (priceSeek P x) as [[n T] v]. destruct Step as [(L & _ & _ & _ & _ & V & _) Short].
 split;[exact (proj2 L)|]. split;[exact V|]. split;[exact Short|].
 destruct Short as (i & m & Bill & _).
 pose proof (small_cost P (P+(P-n)) n T i m ltac:(clear -L;lia) Bill) as Paid.
 unfold enoughSlot in Gate. fold P in Gate. pose proof (scale_pos P) as Size. clear -Gate Size Paid.
 change ((4100<=g)%N /\ shortCost (P+(P-n)) n T<=Z.of_N g-4). split;[nia|lia].
Qed.
From L3 Require Import lin3e775_slot.
Local Open Scope Z_scope.
Local Opaque shortCost shortToken priceSeek sixGap.
Theorem row_switch d r u z g R :
 let P:=dP d in let x:=rowPrice d r u in let h:=(u/2)%nat in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 switchPrice d x g ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R
  [(passGaps d r (S u) h,None,None)] (shortBack P x g R).
Proof.
 intros P x h V Long Dig Pres Band X G s b Hs EX EG l _.
 pose proof (proj1 (proj2 V)) as Sz. fold P in Sz.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=rowIn d r u) by (rewrite EG;fold P;ring).
 destruct (to_slot d r u z s b G V Long (switch_limit _ _ Sz (proj1 (proj2 Band))) Pres Hs Er)
    as (Bs & a & c & Path & EBl & Due).
 pose proof (switch_short_cost d x g a c Band (Dig u h (le_n _) (le_n _)) Due) as A.
 unfold shortBack. cbv zeta in A. fold P in A. destruct (priceSeek P x) as [[n T] v].
 destruct A as (Np & V0 & Short & Hg & Room).
 destruct (reach_walk _ _ _ _ _ _ _ _ _ _ _ _ Path Np V0 Short g l R Hg Room)
    as (Ge & Tok & Run). fold P in Tok,Run.
 set (q:=(P+(P-n))%nat) in *. set (B:=shortToken q n T) in *.
 set (tail:=sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R) in *.
 exists (Z.to_N v::Bs),(Z.to_N B),tail. split.
 - unfold Arr. cbn [btoks ls flat_map]. rewrite denZ_cons,denA_some by (pose proof (proj1 Sz);lia).
   exact Run.
 - split;[exact Ge|]. split;[lia|].
   set (K:=KR P).
   assert (EBl':map Z.of_N (rev Bs)++[Z.of_N (Z.to_N v)]=
     X::(map (fun x=>K+6-3*x) (map (valueAt d r u) (seq 0 h))++[v])).
   { rewrite EBl. unfold labels. rewrite EX,map_map,Z2N.id by lia. reflexivity. }
   destruct (newGs_vals _ _ _ _ EBl') as [F1 F2].
   assert (EF:fst (newGs Bs (Z.to_N v))=Z.to_N X) by (rewrite <-F1,N2Z.id;reflexivity).
   rewrite gapsR_cons,gapsR_new,EF,F2,map_app,map_map.
   assert (EMp:map (fun x:Z=>Z.to_N (K+6-3*x-2)) (map (valueAt d r u) (seq 0 h))=
           map (fun x:Z=>Z.to_N (K+4-3*x)) (map (valueAt d r u) (seq 0 h))).
   { apply map_ext. intro x0. f_equal. lia. }
   rewrite EMp,trailR_app,denZ_cons. cbn [runsA runsB runsZ map].
   rewrite trailRuns_den. replace (Z.to_N B-2)%N with (Z.to_N (B-2)) by lia.
   unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1)%nat with u by lia.
   reflexivity.
Qed.
