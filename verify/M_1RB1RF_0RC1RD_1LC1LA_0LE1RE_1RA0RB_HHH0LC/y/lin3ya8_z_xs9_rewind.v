(* lin3ya8_z_xs9_rewind: lin3xs9_rewind over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Individual62.
From L3 Require lin3e27_geo.
From L3 Require lin3w14_rewind lin3xs6_z_w14_rewind.
From L3 Require lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e38_lvl lin3e108_l1 lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e717_lean lin3e718_object lin3e718_law lin3e718_paid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e695_drop lin3e716_rear lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e695_law lin3e695_base lin3e719_rewind lin3e719_init lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e786_fields lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3f18_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e717_paid lin3e717_lean lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e259_index lin3e663_rate lin3e664_head lin3e695_law lin3e718_law lin3e718_paid lin3e93_sweep.
From L3 Require Import lin3e717_lean lin3e718_object lin3e718_paid lin3e719_rewind lin3f16_older lin3xs6_z_f16_older lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3f80_f17_row lin3xs6_z_f80_f17_row lin3e787_seed lin3e787_visit lin3e719_init.
From L3 Require Import lin3xs9_rewind.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Local Notation tightAtC := lin3w14_rewind.tightAtC.
Theorem rewind_tight mg k t (f:bool) w s :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in let P:=upperP k in
 let m:=markerAt 2 C in let h:=wideMarker d r C in
 (1<=mg)%Z -> 7<=k -> 0<wideMarker d r q -> rootFirst k C -> 1<=t -> sweepable k (S C) h t ->
 64<=w -> w+S t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r (S C) h t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (rowAt mg P false y 3 e \/ tightAtC k C m /\ margin mg (p4 P) KV 0 (S y) 3 e) /\
  y+savedCount d r (S C) h t=w+S t*(P+3)+m+(if f then 1 else 0) /\
  forall B,den (rearAfter d r C m (S t) B) 0inf=obj (den B 0inf).
Proof.
 intros C d r q P m h R K Lm First T1 Sw Q L A.
 destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & _). fold C d r q m h in Cq,Mb,H,Alt,Keep,G.
 assert (Hm:h<=m) by (destruct Alt as [J|[J _]];lia).
 assert (Lb:savedCount d r (S C) h t<=h).
 { clear -Sw. assert (W:forall x,sweepable k (S C) h x -> savedCount d r (S C) h x<=h).
   { induction x as [|x IH];intro S0;[exact (le_n _)|].
     pose proof (proj1 (proj2 (S0 x ltac:(lia)))) as X. fold d r in X.
     specialize (IH (fun a J=>S0 a ltac:(lia))). cbn [savedCount]. lia. }
   exact (W _ Sw). }
 rewrite Nat.mul_succ_l in L.
 destruct (rewind_c mg k (S C) h t R K ltac:(fold C;lia) Sw f w s Q ltac:(fold d r P;lia) A)
   as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold d r P in Rw,Y,I1.
 assert (F1:(match t with 0=>f | S _=>false end)=false) by (destruct t;[lia|reflexivity]).
 rewrite F1 in Rw.
 assert (Y':y1+savedCount d r (S C) h t=w+t*(P+3)+h+(if f then 1 else 0)) by (destruct t;[lia|exact Y]).
 clear Y.
 destruct (lin3xs6_z_w14_rewind.strip_last_c mg k C m y1 e1 R K (le_n _) H Alt Keep G ltac:(lia) ltac:(fold d r h P;lia) Rw)
   as (o2 & l2 & e2 & Run2 & End & I2). fold d r h P in End,I2.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|].
 intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
